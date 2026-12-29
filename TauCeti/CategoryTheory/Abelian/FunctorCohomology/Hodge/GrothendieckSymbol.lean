/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints
import TauCeti.LinearAlgebra.Alternating.IdealCongruence
import TauCeti.LinearAlgebra.Matrix.Determinant.DotProductMinor
import TauCeti.RingTheory.Ideal.Maps

/-!
# Grothendieck's symbol `[dT/T]` in Hodge cohomology

Let `k` be a commutative ring and `d` a natural number. Write `𝔸^d` for affine `d`-space as a
functor on `k`-algebras and `𝔸^d ∖ 0` for its subfunctor of unimodular vectors
(`TauCeti.CommAlgCat.unimodular`). Grothendieck's symbol is the class
```
  [dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)
```
of the cocycle `(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · dT_1 ∧ ⋯ ∧ dT_d` on points `v` of `𝔸^d`
with values in square-zero extensions `A ⊕ A^ι` and witnesses `l_j` with `l_j(v) = 1`. A point
has a witness exactly when it is unimodular, so `CategoryTheory.Witnessed.cocycleClass` turns
this cocycle into a class relative to `𝔸^d ∖ 0`. The witnesses are taken among `d`-tuples in
`A ⊕ A^ι`, and only their components in `A` enter the relation and the cocycle.

For a functor `R` on Hodge pairs corepresented by `c = (A, A^ι)`, a `d`-tuple `f` in `A ⊕ A^ι`
gives a map `R ⟶ 𝔸^d`, and so pulls `[dT/T]` back to a class `[f_ι / f_A]` relative to a
subfunctor `U` of `R` on which `f` is unimodular. The second half of the file proves the
transformation law of these pull-backs: they are compared with the *generalized fractions*
`[x / f_A]`, the classes of the cocycles `(σ, l_1, …, l_d) ↦ det(l_1, …, l_d) · σ(x)` with
`l(f_A) = 1`, which vanish when the coefficient of `x` lies in the ideal spanned by `f_A`.

## Main definitions

* `TauCeti.CommAlgCat.HodgePair.symbolRel d`: the witness relation `l(v) = 1` between `d`-tuples
  `v` and `l` in the square-zero extensions, read on the components in the base algebra.
* `TauCeti.CommAlgCat.HodgePair.symbolCochain d`: the cochain
  `(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι`.
* `TauCeti.CommAlgCat.HodgePair.symbolCocycle d`: the induced map on the cokernel of the
  witnessed boundary `CategoryTheory.Witnessed.boundary`.
* `TauCeti.CommAlgCat.HodgePair.symbolClass d`: the symbol `[dT/T]`, a class in the Hodge
  cohomology (`CategoryTheory.Functor.HodgeCohomology`) of `ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` in degree `d`.
* `TauCeti.CommAlgCat.HodgePair.tupleMap e f`: the map `R ⟶ 𝔸^d` of a `d`-tuple `f` in `A ⊕ A^ι`,
  for `R` corepresented by `c = (A, A^ι)` via `e`.
* `TauCeti.CommAlgCat.HodgePair.symbolPullback e f hf`: the pull-back `[f_ι / f_A]` of the
  cocycle class of `symbolCocycle d` along the induced map `ℤ[R] / ℤ[U] ⟶ ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]`
  (`CategoryTheory.Subfunctor.relativeFreeMap`).
* `TauCeti.CommAlgCat.HodgePair.fracRel`, `TauCeti.CommAlgCat.HodgePair.fracCochain` and
  `TauCeti.CommAlgCat.HodgePair.fracCocycle`: the witness relation, cochain and cocycle of the
  generalized fractions with denominator `f`.
* `TauCeti.CommAlgCat.HodgePair.fracClass e f hf`: the generalized fraction `x ↦ [x / f_A]`.

## Main results

* `TauCeti.CommAlgCat.HodgePair.exists_symbolRel`: every unimodular point has a witness.
* `TauCeti.CommAlgCat.HodgePair.symbolCochain_app_freeMk`: the value of the cochain on a generator.
* `TauCeti.CommAlgCat.HodgePair.boundary_comp_eq_zero_of_app_freeMk_reindex`: a cochain whose
  values on the faces of a point are `det (B without row j) • w`, for a matrix `B` whose rows take
  the value `1` on a vector, is a cocycle, by the vanishing of the alternating sum of maximal
  minors (`Matrix.sum_neg_one_pow_zsmul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`).
  Both `TauCeti.CommAlgCat.HodgePair.boundary_comp_symbolCochain` and
  `TauCeti.CommAlgCat.HodgePair.boundary_comp_fracCochain` are instances.
* `TauCeti.CommAlgCat.HodgePair.toExt_symbolClass`,
  `TauCeti.CommAlgCat.HodgePair.symbolClass_def`: the symbol is the cocycle class of
  `symbolCocycle d`, transported along the identification
  `CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso` of `ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` restricted to
  Hodge pairs with the relative chains of the restricted subfunctor.
* `TauCeti.CommAlgCat.HodgePair.tupleMap_app_apply`, `TauCeti.CommAlgCat.HodgePair.mem_fracRel_iff`,
  `TauCeti.CommAlgCat.HodgePair.fracCochain_app_freeMk`,
  `TauCeti.CommAlgCat.HodgePair.fracClass_apply`, `TauCeti.CommAlgCat.HodgePair.symbolPullback_def`:
  the values of the definitions above.
* `TauCeti.CommAlgCat.HodgePair.symbolPullback_eq_comp_toExt_symbolClass`: `[f_ι / f_A]` is the
  pull-back of the symbol `symbolClass d` along `tupleMap e f`.
* `TauCeti.CommAlgCat.HodgePair.toExt_hodgeCohomologyPullback_symbolClass`: for a map `Φ` to `𝔸^d`
  whose restriction to Hodge pairs is `tupleMap e f`, the pull-back of `symbolClass d` along
  `relativeFreeMap` of `Φ` is `[f_ι / f_A]`.
* `TauCeti.CommAlgCat.HodgePair.symbolPullback_comp_exteriorAction`: if `f_A = M g_A`, then
  `a • [g_ι / g_A] = [a det M · g_ι / f_A]`, the action of `a ∈ k` being composition with
  `exteriorAction a`.
* `TauCeti.CommAlgCat.HodgePair.symbolPullback_eq_zero`: the pull-back vanishes along a tuple that
  is unimodular at every point of `R`.
* `TauCeti.CommAlgCat.HodgePair.fracClass_smul_eq_zero`: `[r • x / f_A] = 0` for `r` in the
  ideal spanned by `f_A` and every `x ∈ ⋀_A A^ι`.
* `TauCeti.CommAlgCat.HodgePair.symbolPullback_transformation`: the transformation law. If
  `f_A = M g_A`, `f_ι ≡ N g_ι` and `det N ≡ a · det M` modulo the ideal spanned by `f_A`, with
  `a ∈ k`, then `[f_ι / f_A] = a • [g_ι / g_A]`; `toExt_symm_symbolPullback_transformation` is the
  same statement in `ExtWithAction exteriorAction`, where `a` acts by scalar multiplication.

## References

* R. Hartshorne, *Residues and Duality*, Lecture Notes in Math. 20, Springer, 1966, III.9
  (Grothendieck's residue symbol). The cocycle presentation here follows [ShortProof].
* [ShortProof]: Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`, declarations `New.Variety.jouanolouRel`,
  `New.Variety.exists_jouanolouRel_of_unimodular`, `New.Variety.detCochain`,
  `New.Variety.detCocycle`, `New.Variety.volumeForm`, `New.Variety.symbolClass`; generalized from
  fields to commutative rings, with the witnesses taken in the square-zero extensions.
* The pull-backs, generalized fractions and the transformation law are adapted from
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` of `leanprover-community/riemann-hypothesis`
  at commit `bc0e48a9c6`, declarations
  `New.Variety.grothendieckSymbol`, `New.Variety.fractionClass`,
  `New.Variety.smul_grothendieckSymbol_eq_fractionClass`, `New.Variety.fractionClass_smul_eq_zero`
  and `New.Variety.grothendieckSymbol_transformation`. Here the congruence of the numerators is
  reduced to `AlternatingMap.map_apply_eq_map_smul_pi_of_sub_mem` instead of an expansion in a
  basis of wedges.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
open TrivSqZeroExt

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- Affine `d`-space evaluated on the square-zero extensions `A ⊕ A^ι` of Hodge pairs. -/
local notation "𝔸ₕ" d:max =>
  sqZeroExt ⋙ opOp (_root_.CommAlgCat _) ⋙ affineSpaceFunctor _ (Fin d)

/-- The witness relation of Grothendieck's symbol: pairs `(v, l)` of `d`-tuples in `A ⊕ A^ι`
whose components in `A` satisfy `l(v) = ∑ j, l_j v_j = 1`. -/
def symbolRel (d : ℕ) : Subfunctor ((𝔸ₕ d) ⊗ (𝔸ₕ d) : HodgePair.{u} k ⥤ Type u) where
  obj X := {p | (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1}
  map {X Y} f p hp := by
    -- `(𝔸ₕ d ⊗ 𝔸ₕ d).map f` is `(sqZeroExt.map f).hom` on each coordinate by definition, but the
    -- tensor of type-valued functors and `affineSpaceFunctor` expose no lemma rewriting to it.
    change (fun j ↦ ((sqZeroExt.map f).hom (p.2 j)).fst) ⬝ᵥ
      (fun j ↦ ((sqZeroExt.map f).hom (p.1 j)).fst) = 1
    refine Eq.trans ?_ ((congrArg f.alg.hom hp).trans (map_one _))
    simp only [dotProduct, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg₂ (· * ·) (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.2 j))
        (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.1 j))

/-- Membership in `symbolRel d`. -/
@[simp]
lemma mem_symbolRel_iff {d : ℕ} {X : HodgePair.{u} k} {p : ((𝔸ₕ d) ⊗ (𝔸ₕ d)).obj X} :
    p ∈ (symbolRel d).obj X ↔ (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1 :=
  Iff.rfl

/-- Every unimodular `d`-tuple `v` in `A ⊕ A^ι` has a witness for `symbolRel d`: the components of
`v` in `A` generate the unit ideal, so some `l ∈ A^d` has `l(v) = 1`. -/
lemma exists_symbolRel (d : ℕ) (X : HodgePair.{u} k) (v : (𝔸ₕ d).obj X)
    (hv : v ∈ ((unimodular k (Fin d)).whiskerLeft sqZeroExt).obj X) :
    ∃ l : (𝔸ₕ d).obj X, (v, l) ∈ (symbolRel d).obj X := by
  have h_top := Ideal.span_range_comp_eq_top (fstHom k X.baseAlg (X.Index → X.baseAlg)).toRingHom
    ((mem_unimodular_iff k).mp ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mp hv))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h_top.ge Submodule.mem_top)
  exact ⟨fun j ↦ inl (c j), mem_symbolRel_iff.mpr (by simp only [dotProduct, fst_inl]; exact hc)⟩

/-- The value of the cochain of Grothendieck's symbol on a generator `(v, l_1, …, l_d)`. -/
private noncomputable def symbolCochainFun (d : ℕ) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) :=
  Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
    ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd)

/-- The cochain of Grothendieck's symbol: a point `v` with `d` witnesses `l_1, …, l_d` goes to
`det(l_1, …, l_d) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι ∈ ⋀_A A^ι`, the determinant taken on the components in
`A` and the exterior product on the components in `A^ι`. -/
noncomputable def symbolCochain (d : ℕ) :
    Witnessed.functor (symbolRel (k := k) d) d ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp where
  app X := AddCommGrpCat.freeDesc (symbolCochainFun d X)
  naturality _ _ f := AddCommGrpCat.freeDesc_naturality
    (F := Witnessed.functor (symbolRel d) d) (H := exteriorAddCommGrp) (symbolCochainFun d) f
    -- `(Witnessed.functor (symbolRel d) d).map f` is `(sqZeroExt.map f).hom` on each coordinate.
    fun _ ↦ (exteriorAddCommGrp_map_det_smul_ιMulti f _ _).symm

/-- The value of `symbolCochain d` on a generator. -/
lemma symbolCochain_app_freeMk (d : ℕ) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    (symbolCochain d).app X (AddCommGrpCat.freeMk t) =
      (Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  dsimp only [symbolCochain]
  exact AddCommGrpCat.freeDesc_apply _ t

/-- A cochain `φ` on points with `d` witnesses is a cocycle if there are, for each point `t` with
`d + 1` witnesses, a `(d + 1) × d` matrix `B t` and a vector `v t` over the base algebra with
`B t i ⬝ᵥ v t = 1` for every row `i`, and `w t ∈ ⋀_A A^ι`, such that `φ` takes the value
`det (B t without row j) • w t` on the `j`-th face of `t`: the alternating sum of these maximal
minors vanishes. -/
lemma boundary_comp_eq_zero_of_app_freeMk_reindex {V L : HodgePair.{u} k ⥤ Type u}
    {rel : Subfunctor (V ⊗ L)} {d : ℕ}
    (φ : Witnessed.functor rel d ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp)
    (B : ∀ X, (Witnessed.functor rel (d + 1)).obj X → Matrix (Fin (d + 1)) (Fin d) X.baseAlg)
    (v : ∀ X, (Witnessed.functor rel (d + 1)).obj X → Fin d → X.baseAlg)
    (w : ∀ X, (Witnessed.functor rel (d + 1)).obj X →
      ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
    (hB : ∀ X t i, B X t i ⬝ᵥ v X t = 1)
    (hφ : ∀ X t (j : Fin (d + 1)),
      φ.app X (AddCommGrpCat.freeMk ((Witnessed.reindex rel j.succAbove).app X t)) =
        (((B X t).submatrix j.succAbove id).det • w X t :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) :
    Witnessed.boundary rel d ≫ φ = 0 := by
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [NatTrans.comp_app, AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.free_comp_apply,
    Witnessed.boundary_app_of]
  refine (map_sum (φ.app X).hom _ _).trans ?_
  have e (j : Fin (d + 1)) : (φ.app X).hom ((-1 : ℤ) ^ (j : ℕ) •
      (FreeAddCommGroup.of ((Witnessed.reindex rel j.succAbove).app X t) :
        (Witnessed.functor rel d ⋙ AddCommGrpCat.free).obj X)) =
      ((-1 : ℤ) ^ (j : ℕ) • ((B X t).submatrix j.succAbove id).det) •
        (w X t : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :=
    (map_zsmul (φ.app X).hom _ _).trans ((congrArg _ ((congrArg _
      (AddCommGrpCat.freeMk_eq_of _)).symm.trans (hφ X t j))).trans
      (smul_assoc (_ : ℤ) (_ : X.baseAlg)
        (_ : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))).symm)
  have hz : ∑ j : Fin (d + 1), ((-1 : ℤ) ^ (j : ℕ) • ((B X t).submatrix j.succAbove id).det) •
      (w X t : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) = 0 := by
    rw [← Finset.sum_smul,
      Matrix.sum_neg_one_pow_zsmul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one _
        (v X t) (hB X t), zero_smul]
  exact (Finset.sum_congr rfl fun j _ ↦ e j).trans hz

/-- The cochain of Grothendieck's symbol is a cocycle: the alternating sum of the maximal minors
of a `(d + 1) × d` matrix whose rows all take the value `1` on a vector vanishes. -/
lemma boundary_comp_symbolCochain (d : ℕ) :
    Witnessed.boundary (symbolRel (k := k) d) d ≫ symbolCochain d = 0 :=
  boundary_comp_eq_zero_of_app_freeMk_reindex (symbolCochain d)
    (fun _ t i l ↦ (t.val.2 i l).fst) (fun _ t j ↦ (t.val.1 j).fst)
    (fun X t ↦ ExteriorAlgebra.ιMulti X.baseAlg d fun l ↦ (t.val.1 l).snd)
    (fun _ t i ↦ t.property i) fun X t j ↦ by
      refine (symbolCochain_app_freeMk d _).trans ?_
      simp only [Witnessed.reindex_app_fst, Witnessed.reindex_app_snd]
      -- The witnesses of the `j`-th face are those of `t` composed with `j.succAbove`.
      rfl

/-- The cocycle of Grothendieck's symbol, on the cokernel of the witnessed boundary in degree
`d`. -/
noncomputable def symbolCocycle (d : ℕ) :
    cokernel (Witnessed.boundary (symbolRel (k := k) d) d) ⟶ exteriorAddCommGrp :=
  cokernel.desc _ (symbolCochain d) (boundary_comp_symbolCochain d)

/-- `symbolCocycle d` is induced by `symbolCochain d`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_symbolCocycle (d : ℕ) :
    cokernel.π _ ≫ symbolCocycle (k := k) d = symbolCochain d :=
  cokernel.π_desc _ _ _

section Pullback

open Matrix

variable {R : HodgePair.{u} k ⥤ Type u} {c : HodgePair.{u} k} (e : R.CorepresentableBy c) {d : ℕ}

/-- A `d`-tuple `f` in `A ⊕ A^ι` as a map `R ⟶ 𝔸^d` on Hodge pairs, for `R` corepresented by
`c = (A, A^ι)`: a point `σ : c ⟶ X` of `R` goes to the image of `f` in `X`. This is the Yoneda
map of `f` (`CategoryTheory.Functor.CorepresentableBy.natTransEquiv`). -/
def tupleMap (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) : R ⟶ 𝔸ₕ d :=
  (e.natTransEquiv (𝔸ₕ d)).symm f

/-- The `i`-th entry of `tupleMap e f` at a point `σ` of `R` is the image of `f i` under `σ`.
Not `@[simp]`: `simp` first unfolds the codomain `𝔸ₕ d` through `Functor.comp_obj` and
`opOp_obj`. -/
lemma tupleMap_app_apply (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {X : HodgePair.{u} k} (x : R.obj X) (i : Fin d) :
    (tupleMap e f).app X x i = (sqZeroExt.map (e.homEquiv.symm x)).hom (f i) :=
  -- `𝔸ₕ d` maps a tuple entrywise by `sqZeroExt.map`.
  congrFun (e.natTransEquiv_symm_apply_app (𝔸ₕ d) f x) i

/-- The witness relation of the generalized fractions with denominator `f`: a point `x` of `R`
and a pair `(x, l)` with `l(f(x)) = 1`, read on the components in `A`. -/
def fracRel (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :
    Subfunctor (R ⊗ (R ⊗ 𝔸ₕ d)) :=
  Subfunctor.graph (CartesianMonoidalCategory.fst R (𝔸ₕ d)) ⊓
    (symbolRel d).preimage (tupleMap e f ⊗ₘ CartesianMonoidalCategory.snd R (𝔸ₕ d))

/-- Membership in `fracRel e f`. -/
@[simp]
lemma mem_fracRel_iff (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {X : HodgePair.{u} k} {p : (R ⊗ (R ⊗ 𝔸ₕ d)).obj X} :
    p ∈ (fracRel e f).obj X ↔
      p.2.1 = p.1 ∧ ((tupleMap e f).app X p.1, p.2.2) ∈ (symbolRel d).obj X := by
  simp only [fracRel, Subfunctor.min_obj, Set.mem_inter_iff, Subfunctor.preimage_obj,
    Set.mem_preimage]
  -- The projections and `⊗ₘ` of type-valued functors act on the components of pairs.
  exact and_congr (Subfunctor.mem_graph_obj _ p) Iff.rfl

/-- On a subfunctor `U` of `R` on which `f` is unimodular, every point has a witness for
`fracRel e f`. -/
lemma exists_fracRel (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (X : HodgePair.{u} k) (x : R.obj X) (hx : x ∈ U.obj X) :
    ∃ p : (R ⊗ 𝔸ₕ d).obj X, (x, p) ∈ (fracRel e f).obj X := by
  obtain ⟨l, hl⟩ := exists_symbolRel d X _ (hf X hx)
  exact ⟨(x, l), (mem_fracRel_iff e f).mpr ⟨rfl, hl⟩⟩

/-- The value of the fraction cochain of `x ∈ ⋀_A A^ι` on a generator `(σ, l_1, …, l_d)`. -/
private noncomputable def fracCochainFun (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (fracRel e f) d).obj X) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) :=
  Matrix.det (fun i j ↦ ((t.val.2 i).2 j).fst) •
    ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x

/-- For a choice `col` of `m` of the `d` coordinates, the value
`det (l_{a, col b}) · σ(x)` at a point `σ` of `R` with `m` witnesses `l_1, …, l_m`. -/
private noncomputable def colCochainFun (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {m : ℕ} (col : Fin m → Fin d) (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))
    (X : HodgePair.{u} k) (t : (Witnessed.functor (fracRel e f) m).obj X) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) :=
  Matrix.det (fun a b ↦ ((t.val.2 a).2 (col b)).fst) •
    ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x

/-- `colCochainFun e f col x` is natural in the Hodge pair. -/
private lemma colCochainFun_naturality
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) {m : ℕ} (col : Fin m → Fin d)
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) {X Y : HodgePair.{u} k} (g : X ⟶ Y)
    (t : (Witnessed.functor (fracRel e f) m).obj X) :
    colCochainFun e f col x Y ((Witnessed.functor (fracRel e f) m).map g t) =
      exteriorAddCommGrp.map g (colCochainFun e f col x X t) := by
  rw [colCochainFun, colCochainFun, exteriorAddCommGrp_map_apply,
    ExteriorAlgebra.semilinearMap_smul]
  refine congrArg₂ (· • ·) ((congrArg Matrix.det ?_).trans (AlgHom.map_det _ _).symm) ?_
  · ext i j
    rw [Witnessed.functor_map_apply_snd]
    exact fst_sqZeroExt_map_hom_apply g _
  · rw [Witnessed.functor_map_apply_fst, ← exteriorAddCommGrp_map_apply,
      ← exteriorAddCommGrp_map_apply, ← exteriorAddCommGrp_map_apply, ← e.homEquiv_symm_comp,
      Functor.map_comp]
    exact ConcreteCategory.comp_apply (exteriorAddCommGrp.map (e.homEquiv.symm t.val.1))
      (exteriorAddCommGrp.map g) x

/-- The fraction cochain of `x ∈ ⋀_A A^ι` with denominator `f`: a point `σ` of `R` with witnesses
`l_1, …, l_d` goes to `det(l_1, …, l_d) · σ(x)`. -/
noncomputable def fracCochain (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    Witnessed.functor (fracRel e f) d ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp where
  app X := AddCommGrpCat.freeDesc (fracCochainFun e f x X)
  naturality _ _ g := AddCommGrpCat.freeDesc_naturality
    (F := Witnessed.functor (fracRel e f) d) (H := exteriorAddCommGrp) (fracCochainFun e f x) g
    -- `fracCochainFun e f x` is `colCochainFun e f id x`.
    (colCochainFun_naturality e f id x g)

/-- The value of `fracCochain e f x` on a generator. -/
lemma fracCochain_app_freeMk (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (fracRel e f) d).obj X) :
    (fracCochain e f x).app X (AddCommGrpCat.freeMk t) =
      (Matrix.det (fun i j ↦ ((t.val.2 i).2 j).fst) •
        ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  dsimp only [fracCochain]
  exact AddCommGrpCat.freeDesc_apply _ t

/-- The fraction cochain is a cocycle. -/
lemma boundary_comp_fracCochain (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    Witnessed.boundary (fracRel e f) d ≫ fracCochain e f x = 0 :=
  boundary_comp_eq_zero_of_app_freeMk_reindex (fracCochain e f x)
    (fun _ t i l ↦ ((t.val.2 i).2 l).fst) (fun X t j ↦ ((tupleMap e f).app X t.val.1 j).fst)
    (fun _ t ↦ ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x)
    (fun _ t i ↦ ((mem_fracRel_iff e f).mp (t.property i)).2) fun X t j ↦ by
      -- `rw`, not `simp`: the ring map of the point enters the type of `semilinearMap`.
      rw [fracCochain_app_freeMk, Witnessed.reindex_app_fst]
      simp only [Witnessed.reindex_app_snd]
      -- The witnesses of the `j`-th face are those of `t` composed with `j.succAbove`.
      rfl

/-- The fraction cocycle of `x ∈ ⋀_A A^ι` with denominator `f`, on the cokernel of the witnessed
boundary in degree `d`. -/
noncomputable def fracCocycle (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    cokernel (Witnessed.boundary (fracRel e f) d) ⟶ exteriorAddCommGrp :=
  cokernel.desc _ (fracCochain e f x) (boundary_comp_fracCochain e f x)

/-- `fracCocycle e f x` is induced by `fracCochain e f x`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_fracCocycle (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    cokernel.π _ ≫ fracCocycle e f x = fracCochain e f x :=
  cokernel.π_desc _ _ _

/-- The fraction cocycle is additive in the numerator. -/
lemma fracCocycle_add (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (x y : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    fracCocycle e f (x + y) = fracCocycle e f x + fracCocycle e f y := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [Preadditive.comp_add, cokernel_π_fracCocycle, cokernel_π_fracCocycle,
    cokernel_π_fracCocycle]
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  refine (fracCochain_app_freeMk e f (x + y) t).trans ?_
  rw [map_add, smul_add, NatTrans.app_add, AddCommGrpCat.hom_add_apply, fracCochain_app_freeMk,
    fracCochain_app_freeMk]
  -- The same sum, in `⋀_B B^κ` and in the value of `exteriorAddCommGrp` at `X`.
  rfl

/-- For an `(n + 1)`-tuple `f`, the cochain on points with `n` witnesses sending
`(σ, l_1, …, l_n)` to the minor of the `n × (n + 1)` matrix `(l_1, …, l_n)` without column `i`,
times `σ(x)`. -/
private noncomputable def minorCochain {n : ℕ}
    (f : Fin (n + 1) → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) (i : Fin (n + 1))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    Witnessed.functor (fracRel e f) n ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp where
  app X := AddCommGrpCat.freeDesc (colCochainFun e f i.succAbove x X)
  naturality _ _ g := AddCommGrpCat.freeDesc_naturality
    (F := Witnessed.functor (fracRel e f) n) (H := exteriorAddCommGrp)
    (colCochainFun e f i.succAbove x) g (colCochainFun_naturality e f i.succAbove x g)

/-- The value of `minorCochain e f i x` on a generator. -/
private lemma minorCochain_app_freeMk {n : ℕ}
    (f : Fin (n + 1) → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) (i : Fin (n + 1))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (fracRel e f) n).obj X) :
    (minorCochain e f i x).app X (AddCommGrpCat.freeMk t) =
      (Matrix.det (fun a b ↦ ((t.val.2 a).2 (i.succAbove b)).fst) •
        ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  dsimp only [minorCochain]
  exact AddCommGrpCat.freeDesc_apply _ t

/-- The value of `(-1) ^ i • minorCochain e f i x` on the `j`-th signed face of a point with `n + 1`
witnesses `l_1, …, l_{n+1}` is the `(j, i)` cofactor of the matrix `l`, times `σ(x)`. -/
private lemma zsmul_minorCochain_app_face {n : ℕ}
    (f : Fin (n + 1) → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) (i j : Fin (n + 1))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (fracRel e f) (n + 1)).obj X) :
    (((-1 : ℤ) ^ (i : ℕ) • minorCochain e f i x).app X).hom ((-1 : ℤ) ^ (j : ℕ) •
      (FreeAddCommGroup.of ((Witnessed.reindex (fracRel e f) j.succAbove).app X t) :
        (Witnessed.functor (fracRel e f) n ⋙ AddCommGrpCat.free).obj X)) =
      (((-1 : X.baseAlg) ^ ((j : ℕ) + (i : ℕ)) *
        (submatrix (fun a b ↦ ((t.val.2 a).2 b).fst) j.succAbove i.succAbove).det) •
          ExteriorAlgebra.semilinearMap (e.homEquiv.symm t.val.1).mod x :
            ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  have hm := (congrArg ((minorCochain e f i x).app X).hom
    (AddCommGrpCat.freeMk_eq_of ((Witnessed.reindex (fracRel e f) j.succAbove).app X t)).symm
    ).trans (minorCochain_app_freeMk e f i x _)
  rw [Witnessed.reindex_app_fst] at hm
  simp only [Witnessed.reindex_app_snd] at hm
  have hs (D : X.baseAlg) (y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
      (-1 : ℤ) ^ (j : ℕ) • (-1 : ℤ) ^ (i : ℕ) • D • y =
        ((-1 : X.baseAlg) ^ ((j : ℕ) + (i : ℕ)) * D) • y := by
    rw [smul_smul, ← pow_add, ← smul_assoc, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  refine (map_zsmul (((-1 : ℤ) ^ (i : ℕ) • minorCochain e f i x).app X).hom _ _).trans
    (Eq.trans (congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) ?_) (hs _ _))
  rw [NatTrans.app_zsmul]
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) hm

/-- The fraction cocycle of `f_i • x` is `(-1) ^ i` times the boundary of `minorCochain e f i x`, by
the cofactor expansion of `σ(f_i) · det(l_1, …, l_d)` for witnesses with `l_j(σ f) = 1`. -/
private lemma fracCocycle_fst_smul {n : ℕ}
    (f : Fin (n + 1) → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) (i : Fin (n + 1))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    fracCocycle e f ((f i).fst • x) =
      Witnessed.boundaryFromCoker (fracRel e f) n ≫
        ((-1 : ℤ) ^ (i : ℕ) • minorCochain e f i x) := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [cokernel_π_fracCocycle, Witnessed.cokernel_π_boundaryFromCoker_assoc]
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [fracCochain_app_freeMk, ExteriorAlgebra.semilinearMap_smul, NatTrans.comp_app,
    AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.free_comp_apply, Witnessed.boundary_app_of]
  have hl (j : Fin (n + 1)) : (fun b ↦ ((t.val.2 j).2 b).fst) ⬝ᵥ
      (fun b ↦ (e.homEquiv.symm t.val.1).alg.hom (f b).fst) = 1 := by
    have h := ((mem_fracRel_iff e f).mp (t.property j)).2
    rw [mem_symbolRel_iff] at h
    refine (congrArg (_ ⬝ᵥ ·) (funext fun b ↦ ?_)).trans h
    exact ((congrArg TrivSqZeroExt.fst (tupleMap_app_apply e f t.val.1 b)).trans
      (fst_sqZeroExt_map_hom_apply _ (f b))).symm
  refine Eq.trans ?_ ((map_sum (((-1 : ℤ) ^ (i : ℕ) • minorCochain e f i x).app X).hom _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ zsmul_minorCochain_app_face e f i j x t)).symm
  refine Eq.trans ?_ (Finset.sum_smul (R := X.baseAlg)
    (M := ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
  rw [sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one _ _ i hl, mul_comm,
    mul_smul]
  -- The same element, of `⋀_B B^κ` and of the value of `exteriorAddCommGrp` at `X`.
  rfl

/-- For a `d × d` matrix `M` over `A`, the map `(σ, l) ↦ l · σ(M)` on pairs of a point `σ` of `R`
and a `d`-tuple `l` in the square-zero extension, read on the components in the base algebra. -/
private noncomputable def vecMulWitness (M : Matrix (Fin d) (Fin d) c.baseAlg) :
    R ⊗ 𝔸ₕ d ⟶ 𝔸ₕ d where
  app X := TypeCat.ofHom fun p j ↦
    inl (((fun i ↦ (p.2 i).fst) ᵥ* M.map (e.homEquiv.symm p.1).alg.hom) j)
  naturality X Y g := by
    have key (σ : c ⟶ X) (l : Fin d → TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) (j : Fin d) :
        (sqZeroExt.map g).hom (inl (((fun i ↦ (l i).fst) ᵥ* M.map σ.alg.hom) j)) =
          inl (((fun i ↦ ((sqZeroExt.map g).hom (l i)).fst) ᵥ* M.map (σ ≫ g).alg.hom) j) := by
      rw [sqZeroExt_map_hom_inl]
      refine congrArg inl ?_
      simp only [fst_sqZeroExt_map_hom_apply, comp_alg]
      rw [CommAlgCat.hom_comp, AlgHom.coe_comp, ← Matrix.map_map]
      -- `ConcreteCategory.hom` and `CommAlgCat.Hom.hom` agree on morphisms of algebras.
      exact g.alg.hom.toRingHom.map_vecMul (M.map σ.alg.hom) (fun i ↦ (l i).fst) j
    ext p
    funext j
    have h := key (e.homEquiv.symm p.1) p.2 j
    rw [e.homEquiv_symm_comp] at h
    exact h.symm

/-- The components in the base algebra of `vecMulWitness e M` at `(σ, l)` are `l · σ(M)`, by
definition of `vecMulWitness`. -/
private lemma fst_vecMulWitness_app_apply (M : Matrix (Fin d) (Fin d) c.baseAlg)
    {X : HodgePair.{u} k}
    (p : (R ⊗ 𝔸ₕ d).obj X) (j : Fin d) :
    ((vecMulWitness e M).app X p j).fst =
      ((fun i ↦ (p.2 i).fst) ᵥ* M.map (e.homEquiv.symm p.1).alg.hom) j :=
  fst_inl _ _

/-- If `f_A = M g_A`, the map `(tupleMap e g, vecMulWitness e M)` sends the witness relation of the
fractions with denominator `f` to the witness relation `symbolRel d`: if `l(σ f_A) = 1`, then
`(l · σ(M))(σ g_A) = 1`. -/
private lemma tupleMap_vecMulWitness_mem_symbolRel
    (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst)
    (X : HodgePair.{u} k) (x : R.obj X) (p : (R ⊗ 𝔸ₕ d).obj X)
    (hp : (x, p) ∈ (fracRel e f).obj X) :
    ((tupleMap e g).app X x, (vecMulWitness e M).app X p) ∈ (symbolRel (k := k) d).obj X := by
  obtain ⟨x', l⟩ := p
  obtain ⟨hx, hl⟩ := (mem_fracRel_iff e f).mp hp
  -- The first component of the witness `(x', l)` is the base point `x`.
  dsimp only at hx hl
  subst hx
  rw [mem_symbolRel_iff] at hl ⊢
  have hG : (fun j ↦ ((tupleMap e g).app X x' j).fst) =
      (e.homEquiv.symm x').alg.hom ∘ fun j ↦ (g j).fst :=
    funext fun j ↦ (congrArg TrivSqZeroExt.fst (tupleMap_app_apply e g x' j)).trans
      (fst_sqZeroExt_map_hom_apply _ (g j))
  have hF : (fun j ↦ ((tupleMap e f).app X x' j).fst) =
      M.map (e.homEquiv.symm x').alg.hom *ᵥ fun j ↦ ((tupleMap e g).app X x' j).fst := by
    funext j
    rw [hG, tupleMap_app_apply]
    exact (fst_sqZeroExt_map_hom_apply _ (f j)).trans ((congrArg _ (congrFun hM j)).trans
      ((e.homEquiv.symm x').alg.hom.toRingHom.map_mulVec M _ j))
  -- The witness `vecMulWitness e M` has base components `l ᵥ* σ(M)`.
  exact (congrArg (· ⬝ᵥ _) (funext fun j ↦ fst_vecMulWitness_app_apply e M (x', l) j)).trans
    ((dotProduct_mulVec _ _ _).symm.trans ((congrArg _ hF.symm).trans hl))

/-- For `f_A = M g_A`, the comparison of `m`-witnessed points from the fraction relation of `f` to
`symbolRel d`, along `tupleMap e g` on points and `vecMulWitness e M` on witnesses. -/
private noncomputable def fracToSymbol (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst)
    (m : ℕ) :
    Witnessed.functor (fracRel e f) m ⟶ 𝟭 _ ⋙ Witnessed.functor (symbolRel (k := k) d) m :=
  Functor.witnessedComparison (𝟭 _) (symbolRel d) (fracRel e f) (tupleMap e g)
    (vecMulWitness e M) (tupleMap_vecMulWitness_mem_symbolRel e f g hM) m

/-- If some entry of `g` has a unit base component, every point of `R` lies over the unimodular
vectors along `tupleMap e g`. -/
lemma mem_preimage_tupleMap_of_isUnit (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {i : Fin d} (hi : IsUnit (g i).fst) (X : HodgePair.{u} k) (x : R.obj X) :
    x ∈ (((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e g)).obj X :=
  (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mpr ((mem_unimodular_iff k).mpr
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      (by
        rw [tupleMap_app_apply]
        exact (isUnit_iff_isUnit_fst.2 hi).map (sqZeroExt.map (e.homEquiv.symm x)).hom)))

/-- On `d`-witnessed points, `fracToSymbol` pulls the symbol cochain followed by the action of
`a ∈ k` back to the fraction cochain of `a det M · g_ι`, since
`det(l · σ(M)) = det l · σ(det M)`. -/
private lemma whiskerRight_fracToSymbol_comp_symbolCochain_comp_exteriorAction
    (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst)
    (a : k) :
    Functor.whiskerRight (fracToSymbol e f g hM d) AddCommGrpCat.free ≫ symbolCochain d ≫
        (exteriorAction a).asHom =
      fracCochain e f ((algebraMap k c.baseAlg a * M.det) •
        ExteriorAlgebra.ιMulti c.baseAlg d fun i ↦ (g i).snd) := by
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [fracCochain_app_freeMk]
  have hcmp : (Functor.whiskerRight (fracToSymbol e f g hM d) AddCommGrpCat.free).app X
      (AddCommGrpCat.freeMk t) = AddCommGrpCat.freeMk ((fracToSymbol e f g hM d).app X t) :=
    AddCommGrpCat.free_map_apply _ _
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hcmp, symbolCochain_app_freeMk]
  -- `exteriorAddCommGrp` is `moduleCoeff` of the exterior algebra, so its action is `a • _`.
  refine (Functor.moduleScalarAction_app_apply
    (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) a X _).trans ?_
  have hx (i : Fin d) : (t.val.2 i).1 = t.val.1 := ((mem_fracRel_iff e f).mp (t.property i)).1
  have hW : det (fun i j ↦ (((fracToSymbol e f g hM d).app X t).val.2 i j).fst) =
      det (fun i j ↦ ((t.val.2 i).2 j).fst) * det (M.map (e.homEquiv.symm t.val.1).alg.hom) := by
    rw [← det_mul (M := fun i j ↦ ((t.val.2 i).2 j).fst)]
    refine congrArg det (funext fun i ↦ funext fun j ↦ ?_)
    rw [fracToSymbol, Functor.witnessedComparison_app_val_snd]
    refine (fst_vecMulWitness_app_apply e M _ j).trans ?_
    rw [hx]
    exact congrFun (Matrix.mul_apply_eq_vecMul (fun i j ↦ ((t.val.2 i).2 j).fst)
      (M.map (e.homEquiv.symm t.val.1).alg.hom) i).symm j
  have hG : (fun j ↦ (((fracToSymbol e f g hM d).app X t).val.1 j).snd) =
      (e.homEquiv.symm t.val.1).mod ∘ fun j ↦ (g j).snd := by
    refine funext fun j ↦ ?_
    rw [fracToSymbol, Functor.witnessedComparison_app_val_fst, tupleMap_app_apply]
    exact snd_sqZeroExt_map_hom_apply _ _
  refine (congrArg
    (fun y : (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).obj X ↦ a • y)
    (congrArg₂ (fun (r : X.baseAlg) v ↦ r • ExteriorAlgebra.ιMulti X.baseAlg d v) hW hG)).trans ?_
  simp only [ExteriorAlgebra.semilinearMap_smul, ExteriorAlgebra.semilinearMap_ιMulti, map_mul]
  have key (B : X.baseAlg) (φ : c.baseAlg →ₐ[k] X.baseAlg)
      (y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
      a • (B * (M.map φ).det) • y =
        B • ((φ : c.baseAlg →+* X.baseAlg) (algebraMap k c.baseAlg a) *
          (φ : c.baseAlg →+* X.baseAlg) M.det) • y := by
    rw [AlgHom.coe_toRingHom, AlgHom.commutes, AlgHom.map_det, AlgHom.mapMatrix_apply,
      ← algebraMap_smul X.baseAlg a, smul_smul, smul_smul, mul_left_comm]
  exact key _ _ _

end Pullback

variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- Grothendieck's symbol `[dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)`: the class of the cocycle
`(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · dT_1 ∧ ⋯ ∧ dT_d` relative to the unimodular vectors. -/
noncomputable def symbolClass (d : ℕ) :
    (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι
      AddCommGrpCat.free)).HodgeCohomology.{t} d :=
  (ExtWithAction.toExt _).symm ((Ext.mk₀
    ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
    (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
    (zero_add d))

/-- Grothendieck's symbol is the cocycle class of `symbolCocycle d`
(`CategoryTheory.Witnessed.cocycleClass`), transported along
`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`. -/
lemma toExt_symbolClass (d : ℕ) :
    ExtWithAction.toExt _ (symbolClass.{t} (k := k) d) =
      (Ext.mk₀ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
        (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
        (zero_add d) :=
  AddEquiv.apply_symm_apply _ _

/-- `symbolClass d` is the preimage under `ExtWithAction.toExt` of the transported cocycle class
of `symbolCocycle d`. -/
lemma symbolClass_def (d : ℕ) :
    symbolClass.{t} (k := k) d = (ExtWithAction.toExt _).symm ((Ext.mk₀
      ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
      (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
      (zero_add d)) :=
  (AddEquiv.eq_symm_apply _).2 (toExt_symbolClass d)

section Pullback

open Matrix

variable {R : HodgePair.{u} k ⥤ Type u} {c : HodgePair.{u} k} (e : R.CorepresentableBy c) {d : ℕ}


/-- The generalized fraction `[x / f]` of `x ∈ ⋀_A A^ι` with denominator a `d`-tuple `f` in
`A ⊕ A^ι`: the class, relative to a subfunctor `U` of `R` on which `f` is unimodular, of the cocycle
`(σ, l_1, …, l_d) ↦ det(l_1, …, l_d) · σ(x)` on points with witnesses `l_j(f) = 1`. -/
noncomputable def fracClass (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f)) :
    ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg) →+
      Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) exteriorAddCommGrp d :=
  (Witnessed.cocycleClass (exists_fracRel e f hf) exteriorAddCommGrp d).comp
    (AddMonoidHom.mk' (fracCocycle e f) (fracCocycle_add e f))

/-- The generalized fraction `[x / f_A]` is the cocycle class of `fracCocycle e f x`. -/
@[simp]
lemma fracClass_apply (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    fracClass e f hf x =
      Witnessed.cocycleClass (exists_fracRel e f hf) exteriorAddCommGrp d (fracCocycle e f x) :=
  (rfl)

/-- The pull-back `[f_ι / f_A]` of Grothendieck's cocycle class along a `d`-tuple `f` in
`A ⊕ A^ι` that is unimodular on `U`. -/
noncomputable def symbolPullback (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f)) :
    Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) exteriorAddCommGrp d :=
  (Ext.mk₀ (U.relativeFreeMap ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt)
    (tupleMap e f) hf)).comp
    (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
    (zero_add d)

/-- `symbolPullback e f hf` is the cocycle class of `symbolCocycle d`, pulled back along the map
of relative free functors induced by `tupleMap e f`. -/
lemma symbolPullback_def (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f)) :
    symbolPullback e f hf =
      (Ext.mk₀ (U.relativeFreeMap ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt)
        (tupleMap e f) hf)).comp
        (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
        (zero_add d) :=
  (rfl)

/-- `[f_ι / f_A]` is the pull-back of Grothendieck's symbol `symbolClass d` along `tupleMap e f`,
through the identification `CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`. -/
lemma symbolPullback_eq_comp_toExt_symbolClass
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f)) :
    symbolPullback e f hf =
      (Ext.mk₀ (U.relativeFreeMap ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt)
        (tupleMap e f) hf ≫
          ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).inv)).comp
        (ExtWithAction.toExt _ (symbolClass.{t} (k := k) d)) (zero_add d) := by
  rw [toExt_symbolClass, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, symbolPullback_def]

/-- Pulling Grothendieck's symbol back along `relativeFreeMap` of a map `Φ` whose restriction to
Hodge pairs is `tupleMap e f` is `symbolPullback e f`, up to `whiskerLeftCokernelFreeIso`. -/
lemma toExt_hodgeCohomologyPullback_symbolClass {S : _root_.CommAlgCat.{u} k ⥤ Type u}
    {c : HodgePair.{u} k} (e : (sqZeroExt ⋙ S).CorepresentableBy c)
    (Φ : S ⟶ opOp _ ⋙ affineSpaceFunctor k (Fin d))
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (hΦ : Functor.whiskerLeft sqZeroExt Φ = tupleMap e f) {V : Subfunctor S}
    (hV : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage Φ)
    (hf : V.whiskerLeft sqZeroExt ≤
      ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f)) :
    ExtWithAction.toExt _ (NatTrans.hodgeCohomologyPullback
        (V.relativeFreeMap (unimodular.{u, 0, u} k (Fin d)) Φ hV) d (symbolClass.{t} d)) =
      (Ext.mk₀ (V.whiskerLeftCokernelFreeIso sqZeroExt).hom).comp (symbolPullback e f hf)
        (zero_add d) := by
  have hw :=
    Subfunctor.whiskerLeft_relativeFreeMap_comp_whiskerLeftCokernelFreeIso_hom sqZeroExt V _ Φ hV
  rw [← Iso.eq_comp_inv] at hw
  have key : ∀ (ψ : sqZeroExt ⋙ S ⟶ sqZeroExt ⋙ opOp _ ⋙ affineSpaceFunctor k (Fin d))
      (_ : ψ = tupleMap e f) h₁ h₂,
      (V.whiskerLeft sqZeroExt).relativeFreeMap
          ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt) ψ h₁ =
        (V.whiskerLeft sqZeroExt).relativeFreeMap
          ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt) (tupleMap e f) h₂ := by
    rintro _ rfl _ _
    -- the same map of pairs, with two proofs of the same inequality
    rfl
  rw [NatTrans.toExt_hodgeCohomologyPullback, symbolPullback_eq_comp_toExt_symbolClass,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hw, key _ hΦ, Category.assoc]

/-- Let `f` and `g` be `d`-tuples in `A ⊕ A^ι`, unimodular on `U`, whose components in `A`
satisfy `f_A = M g_A` for a matrix `M` over `A`. Then `a • [g_ι / g_A] = [a det M · g_ι / f_A]` for
every `a ∈ k`. -/
lemma symbolPullback_comp_exteriorAction
    (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (hg : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e g))
    {M : Matrix (Fin d) (Fin d) c.baseAlg}
    (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst) (a : k) :
    (symbolPullback e g hg).comp (Ext.mk₀ (exteriorAction a).asHom) (add_zero d) =
      fracClass e f hf ((algebraMap k c.baseAlg a * M.det) •
        ExteriorAlgebra.ιMulti c.baseAlg d fun i ↦ (g i).snd) := by
  -- `fracToSymbol` commutes with reindexing; `freeComparisonMap (𝟭 _)` is `whiskerRight _ free`.
  have hre {m n : ℕ} (σ : Fin m → Fin n) :
      Functor.whiskerRight (Witnessed.reindex (fracRel e f) σ) AddCommGrpCat.free ≫
          Functor.whiskerRight (fracToSymbol e f g hM m) AddCommGrpCat.free =
        Functor.whiskerRight (fracToSymbol e f g hM n) AddCommGrpCat.free ≫
          (𝟭 _).map (Functor.whiskerRight (Witnessed.reindex (symbolRel (k := k) d) σ)
            AddCommGrpCat.free) :=
    Functor.witnessedComparison_reindex (𝟭 _) (symbolRel d) (fracRel e f) (tupleMap e g)
      (vecMulWitness e M) (tupleMap_vecMulWitness_mem_symbolRel e f g hM) σ
  have h := Witnessed.map_cocycleClass (exists_symbolRel d) (exists_fracRel e f hf) (𝟭 _)
    (exteriorAction a).asHom (fun m ↦ Functor.whiskerRight (fracToSymbol e f g hM m)
      AddCommGrpCat.free)
    (Functor.cokernel_π_relativeFreeMap_comp_fromRelative (symbolRel d) (fracRel e f)
      (tupleMap e g) (vecMulWitness e M) (tupleMap_vecMulWitness_mem_symbolRel e f g hM) hg
      (exists_symbolRel d))
    hre (symbolCocycle d)
  rw [Ext.id_mapExactFunctor] at h
  rw [symbolPullback, Ext.comp_assoc_of_third_deg_zero]
  refine h.trans (congrArg (Witnessed.cocycleClass (exists_fracRel e f hf) exteriorAddCommGrp d)
    ((cancel_epi (cokernel.π _)).1 ?_))
  rw [Witnessed.cokernel_π_cokernelMap_assoc, AddMonoidHom.mk'_apply, cokernel_π_fracCocycle,
    Functor.id_map, Functor.id_map, cokernel_π_symbolCocycle_assoc]
  exact whiskerRight_fracToSymbol_comp_symbolCochain_comp_exteriorAction e f g hM a

/-- If `tupleMap e g` sends every point of `R` to a unimodular vector, the pull-back of
Grothendieck's symbol along `g` vanishes. -/
lemma symbolPullback_eq_zero (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hg : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e g))
    (h : ∀ (X : HodgePair.{u} k) (x : R.obj X),
      x ∈ (((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage
        (tupleMap e g)).obj X) :
    symbolPullback e g hg = 0 := by
  rw [symbolPullback, Subfunctor.relativeFreeMap_eq_zero_of_range_le _ _ _ hg
    (by rintro X _ ⟨x, rfl⟩; exact h X x), Ext.mk₀_zero, Ext.zero_comp]

/-- The generalized fraction of `f_i • x` with denominator `f` vanishes: its cocycle
`(σ, l_1, …, l_d) ↦ det(l_1, …, l_d) · σ(f_i) · σ(x)` is the boundary of `minorCochain e f i x`, up
to the sign `(-1) ^ i`. -/
private lemma fracClass_fst_smul_eq_zero
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (i : Fin d) (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    fracClass e f hf ((f i).fst • x) = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    rw [fracClass_apply, fracCocycle_fst_smul]
    exact Witnessed.cocycleClass_boundaryFromCoker_comp _ _

/-- The generalized fraction of `r • x` with denominator `f` vanishes for every `x ∈ ⋀_A A^ι` when
`r` lies in the ideal spanned by the components of `f` in `A`. -/
theorem fracClass_smul_eq_zero (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    {r : c.baseAlg} (hr : r ∈ Ideal.span (Set.range fun i ↦ (f i).fst))
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    fracClass e f hf (r • x) = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
  rw [Finset.sum_smul, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm, mul_smul]
  exact fracClass_fst_smul_eq_zero e f hf i (t i • x)

/-- **Transformation law of Grothendieck's symbol.** Let `f` and `g` be `d`-tuples in `A ⊕ A^ι`
on whose pull-backs `U` lies over the unimodular vectors, and let `I` be the ideal spanned by the
components `v` of `f` in `A`. If `v = M (fst ∘ g)`, the components in `A^ι` satisfy
`(f i).snd ≡ ∑ l, N i l • (g l).snd` modulo `I`, and `det N ≡ a · det M` modulo `I` with `a ∈ k`,
then the pull-back of `[dT/T]` along `f` is `a` times its pull-back along `g`. -/
theorem symbolPullback_transformation (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (hg : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e g))
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k)
    (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ Ideal.span (Set.range fun i ↦ (f i).fst))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ Ideal.span (Set.range fun i ↦ (f i).fst)) :
    symbolPullback e f hf =
      (symbolPullback e g hg).comp (Ext.mk₀ (exteriorAction a).asHom) (add_zero d) := by
  have h_left : symbolPullback e f hf =
      fracClass e f hf (ExteriorAlgebra.ιMulti c.baseAlg d fun i ↦ (f i).snd) := by
    have h := symbolPullback_comp_exteriorAction e f f hf hf (one_mulVec _).symm 1
    rwa [map_one, End.one_asHom, Ext.comp_mk₀_id, map_one, det_one, one_mul, one_smul] at h
  rw [h_left, symbolPullback_comp_exteriorAction e f g hf hg hM a]
  exact AlternatingMap.map_apply_eq_map_smul_pi_of_sub_mem (ExteriorAlgebra.ιMulti c.baseAlg d)
    _ (fracClass e f hf) (fun _ hr _ ↦ fracClass_smul_eq_zero e f hf hr _) N hN ha


/-- The transformation law `symbolPullback_transformation` in `ExtWithAction exteriorAction`, where
`a ∈ k` acts by scalar multiplication: `[f_ι / f_A] = a • [g_ι / g_A]`. -/
theorem toExt_symm_symbolPullback_transformation
    (f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) {U : Subfunctor R}
    (hf : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e f))
    (hg : U ≤ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).preimage (tupleMap e g))
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k)
    (hM : (fun i ↦ (f i).fst) = M *ᵥ fun i ↦ (g i).fst)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ Ideal.span (Set.range fun i ↦ (f i).fst))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ Ideal.span (Set.range fun i ↦ (f i).fst)) :
    (ExtWithAction.toExt (exteriorAction (k := k))).symm (symbolPullback e f hf) =
      a • (ExtWithAction.toExt (exteriorAction (k := k))).symm (symbolPullback e g hg) := by
  rw [ExtWithAction.smul_toExt_symm, symbolPullback_transformation e f g hf hg M N a hM hN ha]
end Pullback

end TauCeti.CommAlgCat.HodgePair
