/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The abelian category of difference modules

For an automorphism of a commutative ring, the category of all linearized Frobenius modules
is abelian. More generally, it suffices that extension of scalars along the endomorphism preserve
finite limits. Addition of horizontal maps comes from addition of the underlying module maps,
and the forgetful functor computes kernels and cokernels.
A short exact sequence splits on underlying modules if the quotient carrier is projective.

We use Mathlib's preadditive structure on algebras for an additive endofunctor. The proof of
abelianity follows Sophie Morel's coimage-image argument in
`Mathlib.Algebra.Category.FGModuleCat.Abelian`, as used in
`TauCeti.CategoryTheory.Monoidal.Center.Abelian`. The forgetful functor preserves the comparison
and reflects isomorphisms.
-/

public section

universe u

namespace TauCeti.FrobeniusModuleCat

open CategoryTheory Limits

variable {S : Type u} [CommRing S] {σ : S →+* S}

noncomputable instance : Preadditive (FrobeniusModuleCat σ) :=
  inferInstanceAs (Preadditive (InducedCategory _ (toAlgebra (σ := σ))))

variable {M N : FrobeniusModuleCat σ}

@[simp] theorem zero_hom_f (M N : FrobeniusModuleCat σ) : (0 : M ⟶ N).hom.f = 0 := (rfl)

@[simp] theorem add_hom_f (f g : M ⟶ N) : (f + g).hom.f = f.hom.f + g.hom.f := (rfl)

@[simp] theorem neg_hom_f (f : M ⟶ N) : (-f).hom.f = -f.hom.f := (rfl)

@[simp] theorem sub_hom_f (f g : M ⟶ N) : (f - g).hom.f = f.hom.f - g.hom.f := (rfl)

@[simp] theorem nsmul_hom_f (n : ℕ) (f : M ⟶ N) : (n • f).hom.f = n • f.hom.f := (rfl)

@[simp] theorem zsmul_hom_f (n : ℤ) (f : M ⟶ N) : (n • f).hom.f = n • f.hom.f := (rfl)

instance : (forget σ).Additive :=
  inferInstanceAs (inducedFunctor (toAlgebra (σ := σ)) ⋙ Endofunctor.Algebra.forget _).Additive

/-- The hom module over the fixed subring acts by scaling the underlying map. -/
noncomputable instance homModule (M N : FrobeniusModuleCat σ) :
    Module (σ.eqLocus (RingHom.id S)) (M ⟶ N) := by
  have hsmul (c : σ.eqLocus (RingHom.id S)) (f : M ⟶ N) :
      (ModuleCat.extendScalars σ).map ((c : S) • f.hom.f) ≫ N.linearization.hom =
        M.linearization.hom ≫ ((c : S) • f.hom.f) := by
    let H := homSubmodule (σ.eqLocus (RingHom.id S)) (fun a ↦ a.property) M N
    have hf : f.hom.f.hom ∈ H := (mem_homSubmodule_iff _ _ M N).mpr (map_frobenius f)
    exact (map_comp_linearization_hom_iff _).mpr
      ((mem_homSubmodule_iff _ _ M N).mp (H.smul_mem c hf))
  letI : SMul (σ.eqLocus (RingHom.id S)) (M ⟶ N) :=
    ⟨fun c f ↦ homMk ((c : S) • f.hom.f) (hsmul c f)⟩
  exact Function.Injective.module (σ.eqLocus (RingHom.id S))
    ((forget σ).mapAddHom (X := M) (Y := N)) (forget σ).map_injective
    (fun c f ↦ homMk_hom_f ((c : S) • f.hom.f) (hsmul c f))

/-- Scalar multiplication by a fixed element acts on the underlying module map. -/
@[simp]
theorem smul_hom_f {M N : FrobeniusModuleCat σ} (c : σ.eqLocus (RingHom.id S)) (f : M ⟶ N) :
    (c • f).hom.f = (c : S) • f.hom.f :=
  homMk_hom_f _ _

/-- `FrobeniusModuleCat σ` is linear over the fixed subring `σ.eqLocus (RingHom.id S)`. -/
noncomputable instance : Linear (σ.eqLocus (RingHom.id S)) (FrobeniusModuleCat σ) where
  homModule M N := homModule M N
  smul_comp _ _ _ c f g := hom_ext <| by simp
  comp_smul _ _ _ f c g := hom_ext <| by simp

/-- Finite direct sums of linearized modules exist for every ring endomorphism. -/
instance : HasFiniteBiproducts (FrobeniusModuleCat σ) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The forgetful functor computes finite biproducts on the underlying modules. -/
instance {J : Type*} [Finite J] : PreservesBiproductsOfShape J (forget σ) :=
  preservesBiproductsOfShape_of_preservesCoproductsOfShape _

/-- Binary direct sums `M ⊞ N` of linearized modules exist for every ring endomorphism. -/
instance : HasBinaryBiproducts (FrobeniusModuleCat σ) :=
  hasBinaryBiproducts_of_finite_biproducts _

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
/-- The carrier of a binary direct sum of finite modules is finite. -/
instance [Module.Finite S M.carrier] [Module.Finite S N.carrier] :
    Module.Finite S (M ⊞ N).carrier := by
  let e : (M.carrier × N.carrier) ≃ₗ[S] (M ⊞ N).carrier :=
    ((forget σ).mapBiprod M N ≪≫
      ModuleCat.biprodIsoProd ((forget σ).obj M) ((forget σ).obj N)).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- Linearized Frobenius modules form an abelian category whenever extension of scalars along
the endomorphism preserves finite limits, in particular for every ring automorphism. -/
noncomputable instance [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)] :
    Abelian (FrobeniusModuleCat σ) :=
  have (M N : FrobeniusModuleCat σ) (f : M ⟶ N) : IsIso (Abelian.coimageImageComparison f) :=
    have := IsIso.of_isIso_fac_right
      (Abelian.PreservesCoimage.hom_coimageImageComparison (forget σ) f).symm
    isIso_of_reflects_iso _ (forget σ)
  Abelian.ofCoimageImageComparisonIsIso

noncomputable example (e : S ≃+* S) : Abelian (FrobeniusModuleCat e.toRingHom) := inferInstance

end TauCeti.FrobeniusModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- The underlying linear map of an epimorphism of Frobenius modules is surjective. -/
theorem TauCeti.FrobeniusModuleCat.surjective_hom_f_of_epi
    {M N : FrobeniusModuleCat σ} (g : M ⟶ N) [Epi g] : Function.Surjective g.hom.f :=
  (ModuleCat.epi_iff_surjective _).mp ((FrobeniusModuleCat.forget σ).map_epi g)

/-- A monomorphism is injective on the underlying module when scalar extension is left exact. -/
theorem TauCeti.FrobeniusModuleCat.injective_hom_f_of_mono
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    {M N : FrobeniusModuleCat σ} (f : M ⟶ N) [Mono f] : Function.Injective f.hom.f :=
  (ModuleCat.mono_iff_injective _).mp ((FrobeniusModuleCat.forget σ).map_mono f)

/-- The first arrow is injective on the underlying modules. -/
theorem CategoryTheory.ShortComplex.ShortExact.frobeniusModuleCat_injective_f
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    {S : ShortComplex (FrobeniusModuleCat σ)} (hS : S.ShortExact) :
    Function.Injective S.f.hom.f :=
  by
    have := hS.mono_f
    exact FrobeniusModuleCat.injective_hom_f_of_mono S.f

/-- The second arrow is surjective on the underlying modules. -/
theorem CategoryTheory.ShortComplex.ShortExact.frobeniusModuleCat_surjective_g
    {S : ShortComplex (FrobeniusModuleCat σ)} (hS : S.ShortExact) :
    Function.Surjective S.g.hom.f := by
  have := hS.epi_g
  exact FrobeniusModuleCat.surjective_hom_f_of_epi S.g

/-- The underlying module sequence of a short exact sequence of linearized Frobenius modules
with projective quotient carrier splits. -/
noncomputable def
  CategoryTheory.ShortComplex.ShortExact.splittingMapFrobeniusModuleCatForgetOfProjective
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    {S₀ : ShortComplex (FrobeniusModuleCat σ)} (hS : S₀.ShortExact)
    [hp : Module.Projective R S₀.X₃.carrier] :
    (S₀.map (FrobeniusModuleCat.forget σ)).Splitting := by
  have : Module.Projective R ((S₀.map (FrobeniusModuleCat.forget σ)).X₃) := hp
  exact (hS.map_of_exact (FrobeniusModuleCat.forget σ)).splittingOfProjective
