/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Cohomology

/-!
# The cohomology of a graded piece of the index filtration

The `p`-th graded piece `⊕_{ind x = p} ℳ ⊗ ⟨x⟩` of the index filtration of a twisted complex is
the twisted complex of the zero cocycle on the generators of index `p`
(`TauCeti.indexGradedPieceComplex`). It carries the differential `dM` on every component, so its
cohomology splits as a product over the generators of index `p` of the cohomology of `ℳ`, shifted
by `p`: in total degree `n`, the component of a generator `x` lies in `ℳ (n + p)`.

The shifted complex is `TauCeti.shiftedModuleComplex hM p`, whose degree-`n` term is `ℳ (n + p)`,
lifted to the universe of the twisted complex.  The splitting is assembled from the chain maps
evaluating a family at a generator (`TauCeti.indexGradedPieceEval`) and inserting an element at a
generator (`TauCeti.indexGradedPieceSingle`), which are inverse to each other up to the sum over
the generators.

The cohomology of `shiftedModuleComplex hM p` in degree `n` is the piece `H^{n + p}(ℳ)` of the
intrinsic cohomology `H(ℳ)` (`TauCeti.shiftedModuleComplexHomologyEquiv`), the class of a cycle
going to its class in `H(ℳ)`. Both are the quotient of the homogeneous cycles of degree `n + p` by
those that are boundaries; a homogeneous cycle that is the differential of some element is the
differential of the homogeneous component of that element one degree lower.

A morphism `f : ℳ → 𝒩` of DG right modules, restricted to the pieces `ℳ (n + p) → 𝒩 (n + p)`, is a
morphism of shifted complexes (`TauCeti.shiftedModuleComplexMap`), functorial in `f`. Under the
identifications above it induces on cohomology the map `H^{n + p}(ℳ) → H^{n + p}(𝒩)` of `f`
(`TauCeti.shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap`).

## Main definitions

* `TauCeti.shiftedModuleComplex hM p`: the complex `ℳ`, reindexed so that its degree-`n` term is
  `ℳ (n + p)`.
* `TauCeti.indexGradedPieceComplex hM ind p`: the twisted complex of the zero cocycle on the
  generators of index `p`.
* `TauCeti.indexGradedPieceHomologyIso`: the cohomology of the `p`-th graded piece is the product
  over the generators of index `p` of the cohomology of `shiftedModuleComplex hM p`.
* `TauCeti.shiftedModuleComplexHomologyEquiv`: the cohomology of `shiftedModuleComplex hM p` in
  degree `n` is `H^{n + p}(ℳ)`.
* `TauCeti.shiftedModuleComplexMap`: the morphism of shifted module complexes induced by a
  morphism of DG right modules.

## Main results

* `TauCeti.isIso_indexGradedPieceEval`: at the only generator of index `p`, the evaluation is an
  isomorphism of complexes, with inverse the insertion.
* `TauCeti.shiftedModuleComplexHomologyEquiv_homologyπ`: the identification sends the class of a
  cycle to its class in `H(ℳ)`, and `TauCeti.shiftedModuleComplexHomologyEquiv_symm_mk`: its
  inverse sends the class of a homogeneous cycle of `ℳ` to the class of the corresponding cycle.
* `TauCeti.isZero_shiftedModuleComplex_homology_iff`: the cohomology of the shifted complex
  vanishes in degree `n` exactly when `H^{n + p}(ℳ)` does.
* `TauCeti.isZero_indexGradedPieceComplex_homology`: the cohomology of the `p`-th graded piece
  vanishes in degree `n` when `H^{n + p}(ℳ)` does.
* `TauCeti.shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap`: on
  cohomology, `shiftedModuleComplexMap` is the map induced by the morphism of DG right modules.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe uR uA uM uP

section Complex

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P : Type uP} [Fintype P] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (hM : IsDGRightModule h ℳ dM)

/-- The complex of a differential graded right module, reindexed so that its degree-`n` term is
`ℳ (n + p)`, and lifted to a universe containing `uP`. -/
noncomputable def shiftedModuleComplex (p : ℤ) : CochainComplex (ModuleCat.{max uM uP} R) ℤ :=
  gradedCochainComplexLift.{uR, uM, uP} (fun n ↦ ℳ (n + p)) dM
    (hM.isHomogeneous.reindex p) fun _ x ↦ hM.sq_zero x

/-- The degree-`n` term of `shiftedModuleComplex hM p` is `ℳ (n + p)`. -/
noncomputable def shiftedModuleComplexXEquiv (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n ≃ₗ[R] ℳ (n + p) :=
  (eqToIso (gradedCochainComplexLift_X n)).toLinearEquiv.trans ULift.moduleEquiv

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The differential of `shiftedModuleComplex hM p` is `dM`. -/
theorem shiftedModuleComplexXEquiv_d (p n : ℤ)
    (x : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hM p (n + 1)
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom x) : M) =
      dM (shiftedModuleComplexXEquiv hM p n x) := by
  have key := gradedCochainComplexLift_d_apply.{uR, uM, uP} (ℳ := fun n ↦ ℳ (n + p))
    (hdeg := hM.isHomogeneous.reindex p) (hsq := fun _ x ↦ hM.sq_zero x) n
    (shiftedModuleComplexXEquiv hM p n x)
  -- `shiftedModuleComplexXEquiv` is the `eqToHom` of `gradedCochainComplexLift_X` followed by
  -- `ULift.down`, which the inverse transport in `key` cancels.
  rw [show (eqToHom (gradedCochainComplexLift_X n).symm)
      (ULift.up (shiftedModuleComplexXEquiv hM p n x)) = x from
    (eqToIso (gradedCochainComplexLift_X.{uR, uM, uP} (hdeg := hM.isHomogeneous.reindex p)
      (hsq := fun _ x ↦ hM.sq_zero x) n)).hom_inv_id_apply x] at key
  exact key

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The value of an element of degree `n` of `shiftedModuleComplex hM p` lies in `ℳ j` for every
`j = n + p`. -/
theorem shiftedModuleComplexXEquiv_mem {p n j : ℤ} (hj : j = n + p)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hM p n α : M) ∈ ℳ j :=
  hj ▸ (shiftedModuleComplexXEquiv hM p n α).property

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- Transport along an equality of degrees does not change the underlying element of `ℳ`. -/
theorem shiftedModuleComplexXEquiv_XIsoOfEq_hom (p i j : ℤ) (hij : i = j)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X i) :
    (shiftedModuleComplexXEquiv hM p j
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).XIsoOfEq hij).hom.hom z) : M) =
      shiftedModuleComplexXEquiv hM p i z := by
  subst hij
  rfl

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- A cycle of `shiftedModuleComplex hM p` is a cycle of `ℳ`. -/
theorem shiftedModuleComplexXEquiv_d_eq_zero_iff (p n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0 ↔
      dM (shiftedModuleComplexXEquiv hM p n α) = 0 := by
  rw [← shiftedModuleComplexXEquiv_d, ← ZeroMemClass.coe_zero (ℳ (n + 1 + p)),
    ← map_zero (shiftedModuleComplexXEquiv hM p (n + 1)), Subtype.coe_inj,
    (shiftedModuleComplexXEquiv hM p (n + 1)).injective.eq_iff]

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The class of an element of `shiftedModuleComplex hM p` whose value is `dM` of a value of the
previous degree vanishes. -/
theorem shiftedModuleComplex_homologyπ_eq_zero (p n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n)
    (hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0)
    (b : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X (n - 1))
    (hb : (shiftedModuleComplexXEquiv hM p n α : M) = dM (shiftedModuleComplexXEquiv hM p _ b)) :
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α (n + 1) (by simp) hα) =
      0 := by
  refine ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_eq_zero_iff (n := n)
    (m := n - 1) (by simp) _).2 ⟨b, ?_⟩
  refine (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_iCycles_injective n ?_
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext ?_)
  have hd := shiftedModuleComplexXEquiv_d hM p (n - 1) b
  rw [sub_add_cancel] at hd
  rw [hd, hb]

variable (ind : P → ℤ) (p : ℤ)

/-- The twisted complex of the zero cocycle on the generators of index `p`, that is
`⊕_{ind x = p} ℳ ⊗ ⟨x⟩` with the differential `dM` applied to every component. It is the graded
piece `F_p / F_{p-1}` of the index filtration. -/
noncomputable abbrev indexGradedPieceComplex : CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  (0 : TwistingCocycle 𝒜 d {x : P // ind x = p} fun x ↦ ind x).twistedCochainComplex dM hM

/-- The degree-`n` term of `indexGradedPieceComplex hM ind p` is the module of families of total
degree `n` indexed by the generators of index `p`. -/
noncomputable abbrev indexGradedPieceComplexXEquiv (n : ℤ) :
    (indexGradedPieceComplex hM ind p).X n ≃ₗ[R]
      twistedTotalGrading ℳ (fun x : {x : P // ind x = p} ↦ ind x) n :=
  twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM n

/-- The differential of `indexGradedPieceComplex hM ind p` is `dM`, applied to every component. -/
theorem indexGradedPieceComplexXEquiv_d (n : ℤ) (f : (indexGradedPieceComplex hM ind p).X n)
    (x : {x : P // ind x = p}) :
    (indexGradedPieceComplexXEquiv hM ind p (n + 1)
        (((indexGradedPieceComplex hM ind p).d n (n + 1)).hom f) : {x : P // ind x = p} → M) x =
      dM ((indexGradedPieceComplexXEquiv hM ind p n f : {x : P // ind x = p} → M) x) := by
  rw [twistedCochainComplexXEquiv_d]
  simp

variable {p}

/-- The evaluation at a generator `x` of index `p`, from the degree-`n` term of the `p`-th graded
piece to `ℳ (n + p)`. -/
noncomputable def indexGradedPieceEvalX (x : {x : P // ind x = p}) (n : ℤ) :
    (indexGradedPieceComplex hM ind p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n :=
  (shiftedModuleComplexXEquiv hM p n).symm.toLinearMap ∘ₗ
    ((LinearMap.proj x ∘ₗ
        (twistedTotalGrading ℳ (fun x : {x : P // ind x = p} ↦ ind x) n).subtype).codRestrict
        (ℳ (n + p)) fun f ↦ by
      have hf := mem_twistedTotalGrading_iff.1 f.property x
      rwa [x.property] at hf) ∘ₗ
    (indexGradedPieceComplexXEquiv hM ind p n).toLinearMap

/-- `indexGradedPieceEvalX` evaluates the underlying family at `x`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_indexGradedPieceEvalX (x : {x : P // ind x = p}) (n : ℤ)
    (f : (indexGradedPieceComplex hM ind p).X n) :
    (shiftedModuleComplexXEquiv hM p n (indexGradedPieceEvalX hM ind x n f) : M) =
      (indexGradedPieceComplexXEquiv hM ind p n f : {x : P // ind x = p} → M) x := by
  simp only [indexGradedPieceEvalX, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  -- The remaining equation holds by unfolding the corestriction of the codomain.
  rfl

/-- **The evaluation at a generator** `x` of index `p`, as a morphism of complexes from the `p`-th
graded piece to `shiftedModuleComplex hM p`. -/
noncomputable def indexGradedPieceEval (x : {x : P // ind x = p}) :
    indexGradedPieceComplex hM ind p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hM p where
  f n := ModuleCat.ofHom (indexGradedPieceEvalX hM ind x n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦
      (shiftedModuleComplexXEquiv hM p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_indexGradedPieceEvalX,
      shiftedModuleComplexXEquiv_indexGradedPieceEvalX, indexGradedPieceComplexXEquiv_d]

/-- `indexGradedPieceEval` evaluates the underlying family at `x`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_indexGradedPieceEval_f (x : {x : P // ind x = p}) (n : ℤ)
    (f : (indexGradedPieceComplex hM ind p).X n) :
    (shiftedModuleComplexXEquiv hM p n (((indexGradedPieceEval hM ind x).f n).hom f) : M) =
      (indexGradedPieceComplexXEquiv hM ind p n f : {x : P // ind x = p} → M) x :=
  shiftedModuleComplexXEquiv_indexGradedPieceEvalX hM ind x n f

variable [DecidableEq P]

/-- The insertion at a generator `x` of index `p`, from `ℳ (n + p)` to the degree-`n` term of the
`p`-th graded piece. -/
noncomputable def indexGradedPieceSingleX (x : {x : P // ind x = p}) (n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n →ₗ[R]
      (indexGradedPieceComplex hM ind p).X n :=
  (indexGradedPieceComplexXEquiv hM ind p n).symm.toLinearMap ∘ₗ
    ((LinearMap.single R (fun _ : {x : P // ind x = p} ↦ M) x ∘ₗ (ℳ (n + p)).subtype).codRestrict
        _ fun α ↦ mem_twistedTotalGrading_iff.2 fun y ↦ by
      by_cases hy : y = x
      · subst hy
        simp [y.property]
      · simp [hy]) ∘ₗ
    (shiftedModuleComplexXEquiv hM p n).toLinearMap

/-- `indexGradedPieceSingleX` inserts an element at `x`. -/
@[simp]
theorem indexGradedPieceComplexXEquiv_indexGradedPieceSingleX (x : {x : P // ind x = p}) (n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (indexGradedPieceComplexXEquiv hM ind p n (indexGradedPieceSingleX hM ind x n α) :
        {x : P // ind x = p} → M) = Pi.single x (shiftedModuleComplexXEquiv hM p n α : M) := by
  simp only [indexGradedPieceSingleX, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  -- The remaining equation holds by unfolding the corestriction of the codomain.
  rfl

/-- **The insertion at a generator** `x` of index `p`, as a morphism of complexes from
`shiftedModuleComplex hM p` to the `p`-th graded piece. -/
noncomputable def indexGradedPieceSingle (x : {x : P // ind x = p}) :
    shiftedModuleComplex.{uR, uA, uM, uP} hM p ⟶ indexGradedPieceComplex hM ind p where
  f n := ModuleCat.ofHom (indexGradedPieceSingleX hM ind x n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (indexGradedPieceComplexXEquiv hM ind p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    funext y
    rw [indexGradedPieceComplexXEquiv_d, indexGradedPieceComplexXEquiv_indexGradedPieceSingleX,
      indexGradedPieceComplexXEquiv_indexGradedPieceSingleX, shiftedModuleComplexXEquiv_d]
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]

/-- `indexGradedPieceSingle` inserts an element at `x`. -/
@[simp]
theorem indexGradedPieceComplexXEquiv_indexGradedPieceSingle_f (x : {x : P // ind x = p})
    (n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (indexGradedPieceComplexXEquiv hM ind p n
        (((indexGradedPieceSingle hM ind x).f n).hom α) : {x : P // ind x = p} → M) =
      Pi.single x (shiftedModuleComplexXEquiv hM p n α : M) :=
  indexGradedPieceComplexXEquiv_indexGradedPieceSingleX hM ind x n α

/-- Inserting at `x` and evaluating at `y` is the identity when `x = y` and zero otherwise. -/
@[reassoc (attr := simp)]
theorem indexGradedPieceSingle_comp_eval (x y : {x : P // ind x = p}) :
    indexGradedPieceSingle hM ind x ≫ indexGradedPieceEval hM ind y =
      if x = y then 𝟙 _ else 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦
    (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext ?_))
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftedModuleComplexXEquiv_indexGradedPieceEval_f,
    indexGradedPieceComplexXEquiv_indexGradedPieceSingle_f]
  split_ifs with hxy
  · subst hxy
    simp
  · simp [Ne.symm hxy]

/-- The sum over the generators of index `p` of evaluating and inserting is the identity of the
`p`-th graded piece. -/
@[simp]
theorem sum_indexGradedPieceEval_comp_single :
    ∑ x : {x : P // ind x = p}, indexGradedPieceEval hM ind x ≫ indexGradedPieceSingle hM ind x =
      𝟙 (indexGradedPieceComplex hM ind p) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦
    (indexGradedPieceComplexXEquiv hM ind p n).injective (Subtype.ext ?_))
  rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, ModuleCat.hom_sum,
    LinearMap.sum_apply, map_sum, Submodule.coe_sum, HomologicalComplex.id_f, ModuleCat.id_apply]
  funext y
  rw [Finset.sum_apply]
  simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    indexGradedPieceComplexXEquiv_indexGradedPieceSingle_f,
    shiftedModuleComplexXEquiv_indexGradedPieceEval_f, Pi.single_apply]
  rw [Finset.sum_eq_single y (fun x _ hx ↦ ite_eq_right fun h : y = x ↦ absurd h.symm hx)
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]

/-- When `x` is the only generator of index `p`, evaluating and inserting at `x` is the identity
of the `p`-th graded piece. -/
theorem indexGradedPieceEval_comp_single_of_forall_eq (x : {x : P // ind x = p})
    (hx : ∀ y : {x : P // ind x = p}, y = x) :
    indexGradedPieceEval hM ind x ≫ indexGradedPieceSingle hM ind x =
      𝟙 (indexGradedPieceComplex hM ind p) := by
  have : Subsingleton {x : P // ind x = p} := ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
  rw [← sum_indexGradedPieceEval_comp_single, Fintype.sum_subsingleton _ x]

omit [DecidableEq P] in
/-- When `x` is the only generator of index `p`, the evaluation at `x` is an isomorphism of
complexes, with inverse the insertion at `x`. -/
theorem isIso_indexGradedPieceEval (x : {x : P // ind x = p})
    (hx : ∀ y : {x : P // ind x = p}, y = x) : IsIso (indexGradedPieceEval hM ind x) := by
  classical
  exact ⟨indexGradedPieceSingle hM ind x, indexGradedPieceEval_comp_single_of_forall_eq hM ind x hx,
    by simp⟩

omit [DecidableEq P] in
/-- When `x` is the only generator of index `p`, the evaluation at `x` is injective on the
cohomology of the `p`-th graded piece. -/
theorem injective_homologyMap_indexGradedPieceEval (x : {x : P // ind x = p})
    (hx : ∀ y : {x : P // ind x = p}, y = x) (n : ℤ) :
    Function.Injective (HomologicalComplex.homologyMap (indexGradedPieceEval hM ind x) n).hom := by
  have := isIso_indexGradedPieceEval hM ind x hx
  exact (asIso (HomologicalComplex.homologyMap (indexGradedPieceEval hM ind x) n)).toLinearEquiv
    |>.injective

/-- **The cohomology of a graded piece of the index filtration**: the cohomology of
`⊕_{ind x = p} ℳ ⊗ ⟨x⟩` in total degree `n` is the product over the generators `x` of index `p`
of the cohomology of `shiftedModuleComplex hM p` in degree `n`, that is of `ℳ` in degree
`n + p`, through the evaluations and insertions at the generators. -/
noncomputable def indexGradedPieceHomologyIso (n : ℤ) :
    (indexGradedPieceComplex hM ind p).homology n ≅
      ∏ᶜ fun _ : {x : P // ind x = p} ↦ (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n
    where
  hom := Pi.lift fun x ↦ HomologicalComplex.homologyMap (indexGradedPieceEval hM ind x) n
  inv := ∑ x : {x : P // ind x = p},
    Pi.π _ x ≫ HomologicalComplex.homologyMap (indexGradedPieceSingle hM ind x) n
  hom_inv_id := by
    rw [Preadditive.comp_sum]
    simp only [limit.lift_π_assoc, Fan.mk_π_app, ← HomologicalComplex.homologyMap_comp]
    have key := (HomologicalComplex.homologyFunctor (ModuleCat.{max uP uM} R) (ComplexShape.up ℤ)
      n).map_sum (fun x : {x : P // ind x = p} ↦
        indexGradedPieceEval hM ind x ≫ indexGradedPieceSingle hM ind x) Finset.univ
    rw [sum_indexGradedPieceEval_comp_single, CategoryTheory.Functor.map_id] at key
    exact key.symm
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun y ↦ ?_
    rw [Category.assoc, limit.lift_π, Fan.mk_π_app, Preadditive.sum_comp, Category.id_comp]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp,
      indexGradedPieceSingle_comp_eval]
    rw [Finset.sum_eq_single y (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left rfl, HomologicalComplex.homologyMap_id, Category.comp_id]
    rw [ite_eq_right hx, HomologicalComplex.homologyMap_zero, comp_zero]

/-- The component at a generator `x` of `indexGradedPieceHomologyIso` is the map in cohomology of
the evaluation at `x`. -/
@[reassoc (attr := simp)]
theorem indexGradedPieceHomologyIso_hom_π (n : ℤ) (x : {x : P // ind x = p}) :
    (indexGradedPieceHomologyIso hM ind n).hom ≫ Pi.π _ x =
      HomologicalComplex.homologyMap (indexGradedPieceEval hM ind x) n :=
  limit.lift_π _ _

/-- The inverse of `indexGradedPieceHomologyIso` is the sum of the maps in cohomology of the
insertions at the generators. -/
theorem indexGradedPieceHomologyIso_inv (n : ℤ) :
    (indexGradedPieceHomologyIso hM ind (p := p) n).inv = ∑ x : {x : P // ind x = p},
      Pi.π _ x ≫ HomologicalComplex.homologyMap (indexGradedPieceSingle hM ind x) n :=
  -- The inverse is given by this sum in the definition of the isomorphism.
  (rfl)

end Complex

section Cohomology

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (hM : IsDGRightModule h ℳ dM)

/-- The value in `ℳ` of a cycle of `shiftedModuleComplex hM p` is a cycle of `ℳ`. -/
private theorem dM_shiftedModuleComplexXEquiv_iCycles (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    dM (shiftedModuleComplexXEquiv hM p n
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z)) = 0 :=
  (shiftedModuleComplexXEquiv_d_eq_zero_iff hM p n _).1
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_d_iCycles_apply n (n + 1) z)

/-- The class in `H^{n + p}(ℳ)` of the value in `ℳ` of a cycle of `shiftedModuleComplex hM p` of
degree `n`. -/
private noncomputable def cyclesToCohomologyGrading (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n →ₗ[R] hM.cohomologyGrading (n + p) where
  toFun z := ⟨Submodule.Quotient.mk ⟨shiftedModuleComplexXEquiv hM p n
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z),
        hM.mem_cycles.mpr (dM_shiftedModuleComplexXEquiv_iCycles hM p n z)⟩,
    hM.quotientMk_mem_cohomologyGrading (shiftedModuleComplexXEquiv hM p n _).property⟩
  map_add' z w := by
    apply Subtype.ext
    rw [Submodule.coe_add, ← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_add, Submodule.coe_add]
  map_smul' r z := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_smul, Submodule.coe_smul_of_tower]

private theorem cyclesToCohomologyGrading_apply (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n z : hM.Cohomology) =
      Submodule.Quotient.mk ⟨shiftedModuleComplexXEquiv hM p n
        ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z),
          hM.mem_cycles.mpr (dM_shiftedModuleComplexXEquiv_iCycles hM p n z)⟩ :=
  (rfl)

private theorem cyclesToCohomologyGrading_surjective (p n : ℤ) :
    Function.Surjective (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.mp hx
  set α := (shiftedModuleComplexXEquiv hM p n).symm ⟨z, hz⟩
  have hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0 := by
    rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
    exact hM.mem_cycles.mp z.property
  refine ⟨(shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α (n + 1) (by simp) hα,
    Subtype.ext ?_⟩
  rw [cyclesToCohomologyGrading_apply]
  congr 1
  ext
  simp [α]

/-- A cycle of `shiftedModuleComplex hM p` has zero class exactly when its value in `ℳ` is a
boundary: a homogeneous boundary is the differential of an element one degree lower. -/
private theorem ker_homologyπ_shiftedModuleComplex (p n : ℤ) :
    LinearMap.ker ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom =
      LinearMap.ker (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker,
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_eq_zero_iff
      (m := n - 1) (by simp),
    ← Subtype.coe_inj, cyclesToCohomologyGrading_apply, Submodule.coe_zero,
    hM.quotientMk_eq_zero_iff, hM.mem_boundaries]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨shiftedModuleComplexXEquiv hM p (n - 1) y, ?_⟩
    have hd := shiftedModuleComplexXEquiv_d hM p (n - 1) y
    rw [sub_add_cancel] at hd
    rw [← hd]
    simp
  · rintro ⟨x, hx⟩
    have hmem : (DirectSum.decompose ℳ x (n - 1 + p) : M) ∈ ℳ (n - 1 + p) :=
      Submodule.coe_mem _
    refine ⟨(shiftedModuleComplexXEquiv hM p (n - 1)).symm ⟨_, hmem⟩, ?_⟩
    apply (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_iCycles_injective n
    apply (shiftedModuleComplexXEquiv hM p n).injective
    ext
    have hd := shiftedModuleComplexXEquiv_d hM p (n - 1)
      ((shiftedModuleComplexXEquiv hM p (n - 1)).symm ⟨_, hmem⟩)
    rw [sub_add_cancel] at hd
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hd, LinearEquiv.apply_symm_apply,
      hM.map_decompose, hx]
    have hdeg : n - 1 + p + 1 = n + p := by ring
    rw [hdeg]
    exact DirectSum.decompose_of_mem_same ℳ (shiftedModuleComplexXEquiv hM p n _).property

/-- **The cohomology of the shifted complex of a DG module is its intrinsic cohomology**: the
cohomology of `shiftedModuleComplex hM p` in degree `n` is the piece `H^{n + p}(ℳ)` of the
cohomology `H(ℳ)`, the class of a cycle going to its class in `H(ℳ)`
(`shiftedModuleComplexHomologyEquiv_homologyπ`). -/
noncomputable def shiftedModuleComplexHomologyEquiv (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n ≃ₗ[R]
      hM.cohomologyGrading (n + p) :=
  (LinearMap.quotKerEquivOfSurjective _
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_surjective n)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_homologyπ_shiftedModuleComplex hM p n) ≪≫ₗ
    (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n).quotKerEquivOfSurjective
      (cyclesToCohomologyGrading_surjective hM p n)

private theorem shiftedModuleComplexHomologyEquiv_homologyπ_apply (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom z) =
      cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n z := by
  rw [shiftedModuleComplexHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z).symm,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The identification of `shiftedModuleComplexHomologyEquiv` sends the class of a cycle `α` of
`shiftedModuleComplex hM p` to the class in `H(ℳ)` of its value in `ℳ`. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_homologyπ (p n m : ℤ)
    (hm : (ComplexShape.up ℤ).next n = m) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n)
    (hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n m).hom α = 0) :
    (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
          ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α m hm hα)) :
        hM.Cohomology) =
      Submodule.Quotient.mk (⟨shiftedModuleComplexXEquiv hM p n α,
        hM.mem_cycles.mpr ((shiftedModuleComplexXEquiv_d_eq_zero_iff hM p n α).1
          (by rwa [← hm, CochainComplex.next] at hα))⟩ : hM.cycles) := by
  rw [shiftedModuleComplexHomologyEquiv_homologyπ_apply, cyclesToCohomologyGrading_apply]
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The inverse of the identification of `shiftedModuleComplexHomologyEquiv` sends the class in
`H^{n + p}(ℳ)` of a cycle `z` of `ℳ` of degree `n + p` to the class of the corresponding cycle of
`shiftedModuleComplex hM p`. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_symm_mk (p n : ℤ) (z : hM.cycles)
    (hz : (z : M) ∈ ℳ (n + p)) :
    (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n).symm
        ⟨Submodule.Quotient.mk z, hM.quotientMk_mem_cohomologyGrading hz⟩ =
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
        ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk
          ((shiftedModuleComplexXEquiv hM p n).symm ⟨z, hz⟩) (n + 1) (by simp) (by
            rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
            exact hM.mem_cycles.mp z.property)) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- The cohomology of `shiftedModuleComplex hM p` vanishes in degree `n` exactly when the piece
`H^{n + p}(ℳ)` of the cohomology of `ℳ` does. -/
theorem isZero_shiftedModuleComplex_homology_iff (p n : ℤ) :
    IsZero ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n) ↔
      hM.cohomologyGrading (n + p) = ⊥ := by
  rw [ModuleCat.isZero_iff_subsingleton, ← Submodule.subsingleton_iff_eq_bot]
  exact (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n).toEquiv.subsingleton_congr

/-- **The cohomology of a graded piece of the index filtration vanishes where that of `ℳ` does.**
If the piece `H^{n + p}(ℳ)` of the cohomology of `ℳ` vanishes, then the `p`-th graded piece
`⊕_{ind x = p} ℳ ⊗ ⟨x⟩` has no cohomology in degree `n`, since that cohomology is a product of
copies of `H^{n + p}(ℳ)` (`TauCeti.indexGradedPieceHomologyIso`). -/
theorem isZero_indexGradedPieceComplex_homology {P : Type uP} [Fintype P]
    [SMulCommClass R Aᵐᵒᵖ M] (ind : P → ℤ) {p n : ℤ} (hH : hM.cohomologyGrading (n + p) = ⊥) :
    IsZero ((indexGradedPieceComplex hM ind p).homology n) := by
  classical
  refine IsZero.of_iso ?_ (indexGradedPieceHomologyIso hM ind (p := p) n)
  rw [IsZero.iff_id_eq_zero]
  exact Pi.hom_ext _ _ fun _ ↦
    ((isZero_shiftedModuleComplex_homology_iff.{uR, uA, uM, uP} hM p n).2 hH).eq_of_tgt _ _

/-- `shiftedModuleComplexHomologyEquiv` in degree `k - p`: the cohomology of
`shiftedModuleComplex hM p` in degree `k - p` is the piece `H^k(ℳ)` of the cohomology of `ℳ`.
This is the form in which the terms of the classical complex of a twisting cocycle are read. -/
noncomputable def shiftedModuleComplexHomologySubEquiv (p k : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p) ≃ₗ[R] hM.cohomologyGrading k :=
  shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p (k - p) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])

@[simp]
theorem coe_shiftedModuleComplexHomologySubEquiv_apply (p k : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p)) :
    (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM p k z : hM.Cohomology) =
      shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p (k - p) z := by
  rw [shiftedModuleComplexHomologySubEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]

end Cohomology

section Map

variable {R : Type uR} {A : Type uA} {M N K : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup K] [Module R K] [Module Aᵐᵒᵖ K] [IsScalarTower R Aᵐᵒᵖ K]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒦 : ℤ → Submodule R K} [DirectSum.Decomposition 𝒦]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒦]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dK : K →ₗ[R] K}
  (hM : IsDGRightModule h ℳ dM) (hN : IsDGRightModule h 𝒩 dN) (hK : IsDGRightModule h 𝒦 dK)

/-- The restriction `ℳ (n + p) → 𝒩 (n + p)` of a morphism of DG right modules, on the degree-`n`
terms of the shifted module complexes. -/
private noncomputable def shiftedModuleComplexMapX (f : DGRightModuleHom hM hN) (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hN p).X n :=
  (shiftedModuleComplexXEquiv hN p n).symm.toLinearMap ∘ₗ
    ((f.toLinearMap.restrictScalars R ∘ₗ (ℳ (n + p)).subtype).codRestrict _ fun x ↦
      GradedFunLike.map_mem f x.property) ∘ₗ (shiftedModuleComplexXEquiv hM p n).toLinearMap

private theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMapX (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (shiftedModuleComplexMapX hM hN f p n α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) := by
  simp only [shiftedModuleComplexMapX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rw [LinearMap.codRestrict_apply (h := fun x ↦ GradedFunLike.map_mem f x.property),
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    DGRightModuleHom.coe_toLinearMap]

/-- **The morphism of shifted module complexes of a morphism of DG coefficients**: a morphism
`f : ℳ → 𝒩` of DG right modules, restricted to the pieces `ℳ (n + p) → 𝒩 (n + p)`, as a morphism
from `shiftedModuleComplex hM p` to `shiftedModuleComplex hN p`. On the summands of the first page
of the index spectral sequence it induces the morphism of index spectral sequences of `f`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_two_f_comp`). -/
noncomputable def shiftedModuleComplexMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    shiftedModuleComplex.{uR, uA, uM, uP} hM p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hN p where
  f n := ModuleCat.ofHom (shiftedModuleComplexMapX hM hN f p n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (shiftedModuleComplexXEquiv hN p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMapX, shiftedModuleComplexXEquiv_d,
      shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_shiftedModuleComplexMapX]
    exact f.map_d' _

/-- `shiftedModuleComplexMap` applies `f` to the underlying elements of `ℳ`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (((shiftedModuleComplexMap hM hN f p).f n).hom α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) :=
  shiftedModuleComplexXEquiv_shiftedModuleComplexMapX hM hN f p n α

/-- The identity of a DG right module induces the identity of the shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_id (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hM (DGRightModuleHom.id hM) p = 𝟙 _ := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext (by simp))

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_comp (f : DGRightModuleHom hM hN) (g : DGRightModuleHom hN hK)
    (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hK (g.comp f) p =
      shiftedModuleComplexMap hM hN f p ≫ shiftedModuleComplexMap hN hK g p := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hK p n).injective
    (Subtype.ext (by simp [DGRightModuleHom.comp_apply]))

/-- **The coefficient map on the cohomology of the shifted complexes is the map on cohomology**:
under the identifications `shiftedModuleComplexHomologyEquiv` of the cohomology of the shifted
complexes with `H^{n + p}(ℳ)` and `H^{n + p}(𝒩)`, the map induced by `shiftedModuleComplexMap` is
the map `f.cohomologyGradingMap (n + p)` induced by `f` on cohomology. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p n : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n) :
    shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hN p n
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) n).hom c) =
      f.cohomologyGradingMap (n + p)
        (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n c) := by
  obtain ⟨α, hα, rfl⟩ := (shiftedModuleComplex.{uR, uA, uM, uP} hM
    p).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) c
  refine Subtype.ext ?_
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.coe_cohomologyGradingMap_apply,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.cohomologyMap_mk]
  congr 1
  ext
  rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f, DGRightModuleHom.cyclesMap_apply_coe]

/-- `shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap` in degree `k - p`, for
the identifications `shiftedModuleComplexHomologySubEquiv` with `H^k(ℳ)` and `H^k(𝒩)`. -/
@[simp]
theorem shiftedModuleComplexHomologySubEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p k : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p)) :
    shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hN p k
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) (k - p)).hom c) =
      f.cohomologyGradingMap k (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM p k c) :=
  Subtype.ext <| by
    rw [coe_shiftedModuleComplexHomologySubEquiv_apply,
      shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap,
      DGRightModuleHom.coe_cohomologyGradingMap_apply,
      DGRightModuleHom.coe_cohomologyGradingMap_apply,
      coe_shiftedModuleComplexHomologySubEquiv_apply]

end Map

end TauCeti
