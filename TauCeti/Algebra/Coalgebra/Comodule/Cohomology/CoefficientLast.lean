/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.CoefficientLast

/-!
# Coefficient maps and cohomology with the coefficient factor last

Moving the coefficient factor from the beginning to the end of the Hochschild cochains
preserves the order of the Hopf factors and the numbering of the cofaces. This file makes
that tensor permutation natural in the coefficient comodule and compares the resulting
cohomology, its degree-zero invariants, and its connecting maps. In particular there is no
sign in the comparison of connecting maps.

The coefficient map in positive degree is the identity on the tensor power of the
bialgebra tensored with the given coefficient morphism. The complex and its differential
are the existing `hochschildCoefficientLastComplex`; the comparison uses
`hochschildComplexIsoCoefficientLast`. Short exact sequences and connecting maps are
transported using Mathlib's homology-sequence API.

For a coordinate Hopf algebra these are the two tensor conventions for rational
cohomology; see Jantzen, *Representations of Algebraic Groups*, Part I, §§4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology.CoefficientLast

universe u v

variable {R : Type u} [CommRing R] {H M N : Type v}

section Cochains

variable [AddCommGroup H] [Module R H] [Coalgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N] [Comodule R H N]

/-- A coefficient morphism acts on the last factor of the Hochschild cochains. -/
noncomputable def cochainsMap (f : Hom R H M N) : (n : ℕ) →
    hochschildCoefficientLastCochains.{u, v, v} R H M n →ₗ[R]
      hochschildCoefficientLastCochains.{u, v, v} R H N n
  | 0 => f.toLinearMap
  | n + 1 => f.toLinearMap.lTensor (hochschildCochains R H H n)

/-- In degree zero the coefficient map is the original morphism. -/
theorem cochainsMap_zero (f : Hom R H M N) : cochainsMap f 0 = f.toLinearMap :=
  (rfl)

/-- In positive degrees the coefficient map tensors the given map on the left by the
identity of the tensor power of the coalgebra. -/
theorem cochainsMap_succ (f : Hom R H M N) (n : ℕ) :
    cochainsMap f (n + 1) = f.toLinearMap.lTensor (hochschildCochains R H H n) :=
  (rfl)

/-- In degree zero the coefficient map applies the given morphism to the vector. -/
@[simp]
theorem cochainsMap_zero_apply (f : Hom R H M N) (m : M) : cochainsMap f 0 m = f m :=
  (rfl)

/-- In positive degrees the coefficient map leaves the bialgebra factors unchanged. -/
@[simp]
theorem cochainsMap_succ_tmul (f : Hom R H M N) (n : ℕ)
    (t : hochschildCochains R H H n) (m : M) :
    cochainsMap f (n + 1) (t ⊗ₜ[R] m) = t ⊗ₜ[R] f m :=
  (rfl)

/-- The identity comodule morphism induces the identity on cochains. -/
-- Simplify identities and composites before they are rewritten as categorical morphisms.
@[simp↓]
theorem cochainsMap_id (n : ℕ) : cochainsMap (Hom.id R H M) n = LinearMap.id := by
  cases n with
  | zero => rfl
  | succ n => exact LinearMap.lTensor_id (hochschildCochains R H H n) M

variable {P : Type v} [AddCommGroup P] [Module R P] [Comodule R H P]

/-- The coefficient map of a composite is the composite of the coefficient maps. -/
@[simp↓]
theorem cochainsMap_comp (g : Hom R H N P) (f : Hom R H M N) (n : ℕ) :
    cochainsMap (g.comp f) n = cochainsMap g n ∘ₗ cochainsMap f n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact LinearMap.lTensor_comp (hochschildCochains R H H n) g.toLinearMap f.toLinearMap

/-- A sum of coefficient morphisms induces the sum of their cochain maps. -/
@[simp]
theorem cochainsMap_add (f f' : Hom R H M N) (n : ℕ) :
    cochainsMap (f + f') n = cochainsMap f n + cochainsMap f' n := by
  cases n with
  | zero => exact Hom.add_toLinearMap f f'
  | succ n => simp only [cochainsMap_succ, Hom.add_toLinearMap, LinearMap.lTensor_add]

end Cochains

variable [Ring H] [Bialgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The tensor permutation is natural in the coefficient comodule. -/
@[simp]
theorem hochschildCoefficientLastEquiv_cochainsMap (f : Hom R H M N) (n : ℕ)
    (x : hochschildCochains R H M n) :
    hochschildCoefficientLastEquiv.{u, v, v} R H N n (Cohomology.cochainsMap f n x) =
      cochainsMap f n (hochschildCoefficientLastEquiv.{u, v, v} R H M n x) := by
  induction n with
  | zero =>
    rw [Cohomology.cochainsMap_zero, cochainsMap_zero,
      hochschildCoefficientLastEquiv_zero_apply.{u, v, v} R H N,
      hochschildCoefficientLastEquiv_zero_apply.{u, v, v} R H M]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h =>
      cases n with
      | zero =>
        rw [Cohomology.cochainsMap_succ, Cohomology.cochainsMap_zero,
          LinearMap.rTensor_tmul, hochschildCoefficientLastEquiv_one.{u, v, v} R H N,
          hochschildCoefficientLastEquiv_one.{u, v, v} R H M,
          TensorProduct.comm_tmul, TensorProduct.comm_tmul]
        exact (cochainsMap_succ_tmul f 0 h x).symm
      | succ n =>
        rw [Cohomology.cochainsMap_succ, LinearMap.rTensor_tmul,
          hochschildCoefficientLastEquiv_succ_succ_tmul R H N n,
          hochschildCoefficientLastEquiv_succ_succ_tmul R H M n, ih]
        obtain ⟨z, rfl⟩ := (hochschildCoefficientLastEquiv.{u, v, v} R H M
          (n + 1)).symm.surjective x
        simp only [LinearEquiv.apply_symm_apply]
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul t m =>
          rw [cochainsMap_succ_tmul, TensorProduct.rightComm_tmul,
            TensorProduct.rightComm_tmul]
          exact (cochainsMap_succ_tmul f (n + 1) (t ⊗ₜ[R] h) m).symm

/-- Coefficient maps commute with the Hochschild differential with coefficients last. -/
theorem hochschildCoefficientLastDifferential_comp_cochainsMap (f : Hom R H M N) (n : ℕ) :
    hochschildCoefficientLastDifferential.{u, v, v} R H N n ∘ₗ cochainsMap f n =
      cochainsMap f (n + 1) ∘ₗ hochschildCoefficientLastDifferential.{u, v, v} R H M n := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (hochschildCoefficientLastEquiv.{u, v, v} R H M n).surjective x
  have hM := LinearMap.congr_fun
    (hochschildCoefficientLastEquiv_comp_hochschildDifferential R H M n) y
  have hN := LinearMap.congr_fun
    (hochschildCoefficientLastEquiv_comp_hochschildDifferential R H N n)
    (Cohomology.cochainsMap f n y)
  have hf := LinearMap.congr_fun (Cohomology.hochschildDifferential_comp_cochainsMap f n) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hM hN hf ⊢
  rw [← hochschildCoefficientLastEquiv_cochainsMap, ← hN, hf,
    hochschildCoefficientLastEquiv_cochainsMap, hM]

variable (R H)

/-- The Hochschild complex with the coefficients last, as a functor of the comodule. -/
-- Exposed because the functor's objects must compute in the types of its component and
-- homology comparisons, as for `Cohomology.cochainComplexFunctor`.
@[expose, simps! obj]
noncomputable def cochainComplexFunctor :
    ComoduleCat.{u, v, v} R H ⥤ CochainComplex (ModuleCat.{v} R) ℕ :=
  (Cohomology.cochainComplexFunctor R H).copyObj
    (fun M ↦ hochschildCoefficientLastComplex.{u, v, v} R H M)
    (fun M ↦ hochschildComplexIsoCoefficientLast.{u, v, v} R H M)

/-- The complex functor acts on the last coefficient factor in every degree. -/
@[simp]
theorem cochainComplexFunctor_map_f {M N : ComoduleCat.{u, v, v} R H} (f : M ⟶ N) (n : ℕ) :
    ((cochainComplexFunctor R H).map f).f n = ModuleCat.ofHom (cochainsMap f n) := by
  -- Unfold the conjugated map with the original complexes explicit for rewriting.
  change ((hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv ≫
    Cohomology.cochainComplexMap f ≫
    (hochschildComplexIsoCoefficientLast.{u, v, v} R H N).hom).f n = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    hochschildComplexIsoCoefficientLast_inv_f, hochschildComplexIsoCoefficientLast_hom_f,
    Cohomology.cochainComplexMap_f]
  -- The complex objects are the degree modules; evaluating the displayed module maps avoids
  -- rewriting those dependent objects inside the composites.
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (hochschildCoefficientLastEquiv_cochainsMap f n _).trans
      (congrArg (cochainsMap f n) ((hochschildCoefficientLastEquiv.{u, v, v}
        R H M n).apply_symm_apply x)))

/-- Moving the coefficient factor to the end gives a natural isomorphism of complex functors. -/
noncomputable def complexFunctorIso :
    Cohomology.cochainComplexFunctor R H ≅ cochainComplexFunctor R H :=
  (Cohomology.cochainComplexFunctor R H).isoCopyObj
    (fun M ↦ hochschildCoefficientLastComplex.{u, v, v} R H M)
    (fun M ↦ hochschildComplexIsoCoefficientLast.{u, v, v} R H M)

/-- The forward comparison acts by the tensor permutation on each comodule. -/
@[simp]
theorem complexFunctorIso_hom_app (M : ComoduleCat.{u, v, v} R H) :
    (complexFunctorIso R H).hom.app M =
      (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom :=
  (rfl)

/-- The inverse comparison acts by the inverse tensor permutation on each comodule. -/
@[simp]
theorem complexFunctorIso_inv_app (M : ComoduleCat.{u, v, v} R H) :
    (complexFunctorIso R H).inv.app M =
      (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv :=
  (rfl)

/-- The coefficient complex functor is additive. -/
instance : (cochainComplexFunctor R H).Additive :=
  Functor.additive_of_iso (complexFunctorIso R H)

/-- Cohomology of the Hochschild complex with the coefficients last. -/
noncomputable abbrev cohomologyFunctor (n : ℕ) :
    ComoduleCat.{u, v, v} R H ⥤ ModuleCat.{v} R :=
  cochainComplexFunctor R H ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- The cohomology functor computes homology of the complex with the coefficients last. -/
theorem cohomologyFunctor_obj (n : ℕ) (M : ComoduleCat.{u, v, v} R H) :
    (cohomologyFunctor R H n).obj M =
      (hochschildCoefficientLastComplex.{u, v, v} R H M).homology n :=
  (rfl)

/-- The tensor permutation induces a natural isomorphism on cohomology in every degree. -/
noncomputable def cohomologyFunctorIso (n : ℕ) :
    Cohomology.cohomologyFunctor R H n ≅ cohomologyFunctor R H n :=
  Functor.isoWhiskerRight (complexFunctorIso R H) (HomologicalComplex.homologyFunctor _ _ n)

/-- The comparison on cohomology is induced by the existing tensor permutation of complexes. -/
@[simp]
theorem cohomologyFunctorIso_hom_app (n : ℕ) (M : ComoduleCat.{u, v, v} R H) :
    (cohomologyFunctorIso R H n).hom.app M =
      HomologicalComplex.homologyMap (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom n :=
  (rfl)

/-- The inverse comparison on cohomology is induced by the inverse tensor permutation. -/
@[simp]
theorem cohomologyFunctorIso_inv_app (n : ℕ) (M : ComoduleCat.{u, v, v} R H) :
    (cohomologyFunctorIso R H n).inv.app M =
      HomologicalComplex.homologyMap (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv n :=
  (rfl)

/-- Degree-zero cohomology with the coefficients last is the invariant submodule. -/
noncomputable def cohomologyZeroIso (M : ComoduleCat.{u, v, v} R H) :
    (hochschildCoefficientLastComplex.{u, v, v} R H M).homology 0 ≅
      ModuleCat.of R (fixedSubcomodule R H M) :=
  ((cohomologyFunctorIso R H 0).app M).symm ≪≫ Cohomology.cohomologyZeroIso R H M

/-- The tensor permutation preserves the degree-zero identification with invariant vectors. -/
@[reassoc (attr := simp)]
theorem homologyMap_hochschildComplexIsoCoefficientLast_hom_comp_cohomologyZeroIso_hom
    (M : ComoduleCat.{u, v, v} R H) :
    HomologicalComplex.homologyMap (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom 0 ≫
        (cohomologyZeroIso R H M).hom =
      (Cohomology.cohomologyZeroIso R H M).hom :=
  Iso.hom_inv_id_app_assoc (cohomologyFunctorIso R H 0) M _

/-- The invariant-vector identification is natural in coefficient morphisms. -/
@[reassoc]
theorem homologyMap_comp_cohomologyZeroIso_hom {M N : ComoduleCat.{u, v, v} R H} (f : M ⟶ N) :
    HomologicalComplex.homologyMap ((cochainComplexFunctor R H).map f) 0 ≫
        (cohomologyZeroIso R H N).hom =
      (cohomologyZeroIso R H M).hom ≫ ModuleCat.ofHom f.fixedMap := by
  -- The inverse comparison transports naturality from the coefficient-first convention.
  refine ((cohomologyFunctorIso R H 0).inv.naturality_assoc f
    (Cohomology.cohomologyZeroIso R H N).hom).trans ?_
  exact (congrArg ((cohomologyFunctorIso R H 0).inv.app M ≫ ·)
    (Cohomology.homologyMap_comp_cohomologyZeroIso_hom f)).trans (Category.assoc _ _ _).symm

/-- On a degree-zero cocycle the invariant-vector comparison is the original vector. -/
@[simp]
theorem coe_cohomologyZeroIso_hom_homologyπ (M : ComoduleCat.{u, v, v} R H)
    (x : (hochschildCoefficientLastComplex.{u, v, v} R H M).cycles 0) :
    ((cohomologyZeroIso R H M).hom.hom
        (((hochschildCoefficientLastComplex.{u, v, v} R H M).homologyπ 0).hom x) : M) =
      ((hochschildCoefficientLastComplex.{u, v, v} R H M).iCycles 0).hom x := by
  have hπ := congr(ModuleCat.Hom.hom $(HomologicalComplex.homologyπ_naturality
    (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv 0) x)
  have hi := congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i
    (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv 0) x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ hi
  -- Spell out the module maps: the functor's degree-zero object is the homology of this
  -- explicit complex, but rewriting through the dependent object prevents `simp` matching.
  suffices h :
      ((Cohomology.cohomologyZeroIso R H M).hom.hom
        ((HomologicalComplex.homologyMap
          (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv 0).hom
          (((hochschildCoefficientLastComplex.{u, v, v} R H M).homologyπ 0).hom x)) : M) =
        ((hochschildCoefficientLastComplex.{u, v, v} R H M).iCycles 0).hom x from h
  rw [hπ, Cohomology.coe_cohomologyZeroIso_hom_homologyπ]
  -- In degree zero the inverse tensor permutation is the identity on the coefficient module.
  have h0 (m : M) :
      ((hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv.f 0).hom m = m := by
    rw [hochschildComplexIsoCoefficientLast_inv_f]
    exact hochschildCoefficientLastEquiv_zero_symm_apply R H M m
  exact hi.trans (h0 _)

variable {R H}

/-- A short exact sequence of comodules gives a short exact sequence of complexes with the
coefficients last. Consequently Mathlib's homology sequence applies to this convention too. -/
theorem map_cochainComplexFunctor_shortExact [Module.Flat R H]
    {X : ShortComplex (ComoduleCat.{u, v, v} R H)} (hX : X.ShortExact) :
    (X.map (cochainComplexFunctor R H)).ShortExact :=
  ShortComplex.shortExact_of_iso (X.mapNatIso (complexFunctorIso R H))
    (Cohomology.map_cochainComplexFunctor_shortExact hX)

/-- The connecting map in the convention with the coefficient factor last. -/
noncomputable abbrev δ [Module.Flat R H]
    {X : ShortComplex (ComoduleCat.{u, v, v} R H)} (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    (cohomologyFunctor R H i).obj X.X₃ ⟶ (cohomologyFunctor R H j).obj X.X₁ :=
  (map_cochainComplexFunctor_shortExact hX).δ i j hij

/-- The tensor permutation commutes with the connecting maps, without changing their sign. -/
@[reassoc]
theorem δ_comp_cohomologyFunctorIso_hom [Module.Flat R H]
    {X : ShortComplex (ComoduleCat.{u, v, v} R H)} (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    Cohomology.δ hX i j hij ≫ (cohomologyFunctorIso R H j).hom.app X.X₁ =
      (cohomologyFunctorIso R H i).hom.app X.X₃ ≫ δ hX i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (X.mapNatTrans (complexFunctorIso R H).hom)
    (Cohomology.map_cochainComplexFunctor_shortExact hX)
    (map_cochainComplexFunctor_shortExact hX) i j hij

end TauCeti.Comodule.Cohomology.CoefficientLast
