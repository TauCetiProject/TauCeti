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
import TauCeti.CategoryTheory.Exact.KernelCokernelPair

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

/-- Finite direct sums of linearized modules exist for every ring endomorphism. -/
instance : HasFiniteBiproducts (FrobeniusModuleCat σ) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The forgetful functor computes finite biproducts on the underlying modules. -/
instance {J : Type*} [Finite J] : PreservesBiproductsOfShape J (forget σ) :=
  preservesBiproductsOfShape_of_preservesCoproductsOfShape _

/-- Binary direct sums `M ⊞ N` of linearized modules exist for every ring endomorphism. -/
instance : HasBinaryBiproducts (FrobeniusModuleCat σ) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- Linearized Frobenius modules form an abelian category whenever extension of scalars along
the endomorphism preserves finite limits, in particular for every ring automorphism. -/
noncomputable instance [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)] :
    Abelian (FrobeniusModuleCat σ) :=
  have (M N : FrobeniusModuleCat σ) (f : M ⟶ N) : IsIso (Abelian.coimageImageComparison f) :=
    have := IsIso.of_isIso_fac_right
      (Abelian.PreservesCoimage.hom_coimageImageComparison (forget σ) f).symm
    isIso_of_reflects_iso _ (forget σ)
  Abelian.ofCoimageImageComparisonIsIso

/-- A short complex of Frobenius modules is short exact if its underlying module complex is. -/
theorem _root_.CategoryTheory.ShortComplex.shortExact_of_map_frobeniusModuleCat_forget
    (L : ShortComplex (FrobeniusModuleCat σ))
    (h : (L.map (forget σ)).ShortExact) : L.ShortExact := by
  -- The forgetful functor reflects the two universal properties even without
  -- an abelian structure on Frobenius modules.
  have hp := IsKernelCokernelPair.of_map (forget σ)
    (IsKernelCokernelPair.of_shortExact h)
  have := hp.hasHomology
  exact hp.shortExact

noncomputable example (e : S ≃+* S) : Abelian (FrobeniusModuleCat e.toRingHom) := inferInstance

end TauCeti.FrobeniusModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

variable {R : Type u} [CommRing R] {σ : R →+* R}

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
