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
@[simp]
theorem cochainsMap_zero (f : Hom R H M N) : cochainsMap f 0 = f.toLinearMap :=
  (rfl)

/-- In positive degrees the coefficient map leaves the bialgebra factors unchanged. -/
@[simp]
theorem cochainsMap_succ_tmul (f : Hom R H M N) (n : ℕ)
    (t : hochschildCochains R H H n) (m : M) :
    cochainsMap f (n + 1) (t ⊗ₜ[R] m) = t ⊗ₜ[R] f m :=
  (rfl)

end Cochains

variable [Ring H] [Bialgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The tensor permutation is natural in the coefficient comodule. -/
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

/-- The coefficient map between complexes with the coefficients last. -/
noncomputable def cochainComplexMap (f : Hom R H M N) :
    hochschildCoefficientLastComplex.{u, v, v} R H M ⟶
      hochschildCoefficientLastComplex.{u, v, v} R H N :=
  (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).inv ≫ Cohomology.cochainComplexMap f ≫
    (hochschildComplexIsoCoefficientLast.{u, v, v} R H N).hom

/-- The components of the coefficient cochain map act on the last factor. -/
@[simp]
theorem cochainComplexMap_f (f : Hom R H M N) (n : ℕ) :
    (cochainComplexMap f).f n = ModuleCat.ofHom (cochainsMap f n) := by
  rw [cochainComplexMap, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    hochschildComplexIsoCoefficientLast_inv_f, hochschildComplexIsoCoefficientLast_hom_f,
    Cohomology.cochainComplexMap_f]
  -- The complex objects are the degree modules; evaluating the displayed module maps avoids
  -- rewriting those dependent objects inside the composites.
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (hochschildCoefficientLastEquiv_cochainsMap f n _).trans
      (congrArg (cochainsMap f n) ((hochschildCoefficientLastEquiv.{u, v, v}
        R H M n).apply_symm_apply x)))

/-- The tensor permutation intertwines the coefficient cochain maps. -/
@[reassoc]
theorem hochschildComplexIsoCoefficientLast_hom_naturality (f : Hom R H M N) :
    Cohomology.cochainComplexMap f ≫ (hochschildComplexIsoCoefficientLast.{u, v, v} R H N).hom =
      (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom ≫ cochainComplexMap f := by
  simp [cochainComplexMap]

variable (R H)

/-- The Hochschild complex with the coefficients last, as a functor of the comodule. -/
-- Exposed because the functor's objects must compute in the types of its component and
-- homology comparisons, as for `Cohomology.cochainComplexFunctor`.
@[expose] noncomputable def cochainComplexFunctor :
    ComoduleCat.{u, v, v} R H ⥤ CochainComplex (ModuleCat.{v} R) ℕ where
  obj M := hochschildCoefficientLastComplex.{u, v, v} R H M
  map f := cochainComplexMap f
  map_id M := by
    -- The categorical identity is the underlying comodule identity.
    dsimp only [cochainComplexMap]
    rw [show (𝟙 M : M ⟶ M) = Hom.id R H M from rfl, Cohomology.cochainComplexMap_id]
    simp
  map_comp f g := by
    -- Categorical composition is the underlying comodule composition in the opposite order.
    dsimp only [cochainComplexMap]
    rw [show f ≫ g = g.comp f from rfl, Cohomology.cochainComplexMap_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The complex functor acts on the last coefficient factor in every degree. -/
@[simp]
theorem cochainComplexFunctor_map_f {M N : ComoduleCat.{u, v, v} R H} (f : M ⟶ N) (n : ℕ) :
    ((cochainComplexFunctor R H).map f).f n = ModuleCat.ofHom (cochainsMap f n) :=
  cochainComplexMap_f f n

/-- Moving the coefficient factor to the end gives a natural isomorphism of complex functors. -/
noncomputable def complexFunctorIso :
    Cohomology.cochainComplexFunctor R H ≅ cochainComplexFunctor R H :=
  NatIso.ofComponents (fun M ↦ hochschildComplexIsoCoefficientLast.{u, v, v} R H M)
    (fun f ↦ hochschildComplexIsoCoefficientLast_hom_naturality f)

/-- The component of the natural complex comparison is the original tensor permutation. -/
@[simp]
theorem complexFunctorIso_hom_app (M : ComoduleCat.{u, v, v} R H) :
    (complexFunctorIso R H).hom.app M =
      (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom :=
  (rfl)

/-- The inverse component is the inverse tensor permutation. -/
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
theorem homologyMap_comp_cohomologyZeroIso_hom (M : ComoduleCat.{u, v, v} R H) :
    HomologicalComplex.homologyMap (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom 0 ≫
        (cohomologyZeroIso R H M).hom =
      (Cohomology.cohomologyZeroIso R H M).hom :=
  Iso.hom_inv_id_app_assoc (cohomologyFunctorIso R H 0) M _

/-- The invariant-vector identification is natural in coefficient morphisms. -/
@[reassoc]
theorem cohomologyZeroIso_hom_naturality {M N : ComoduleCat.{u, v, v} R H} (f : M ⟶ N) :
    HomologicalComplex.homologyMap (cochainComplexMap f) 0 ≫ (cohomologyZeroIso R H N).hom =
      (cohomologyZeroIso R H M).hom ≫ ModuleCat.ofHom f.fixedMap := by
  apply (cancel_epi (HomologicalComplex.homologyMap
    (hochschildComplexIsoCoefficientLast.{u, v, v} R H M).hom 0)).1
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← hochschildComplexIsoCoefficientLast_hom_naturality,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    homologyMap_comp_cohomologyZeroIso_hom, homologyMap_comp_cohomologyZeroIso_hom_assoc]
  exact Cohomology.homologyMap_comp_cohomologyZeroIso_hom f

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
