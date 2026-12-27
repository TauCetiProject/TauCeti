/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Full

/-!
# Left resolutions by free comodules over a finite subcoalgebra

Let `C` be a flat coalgebra over a commutative ring `R`, let `D` be a coalgebra which is finite and
projective over `R`, and let `f : D → C` be an injective coalgebra map. Let `V` be a comodule over
`C` which is finite and projective over `R`, and whose matrix coefficients lie in `f(D)`. Then `V`
is a comodule over `D`, and it has a left resolution whose terms are finite direct sums of copies of
the free `D`-comodule of rank one. In particular one finite subcoalgebra of `C` contains the matrix
coefficients of all terms of the resolution.

`TauCeti.ComoduleCat.freeResolution` is the functorial resolution over `D`. Its terms are the free
comodules on finite projective modules, which need not be sums of copies of a single comodule.

## Main declarations

* `TauCeti.FGComoduleCat.freeOne`: the free comodule of rank one.
* `TauCeti.FGComoduleCat.exists_biproduct_freeOne_surjective`: covers by its finite direct sums.
* `TauCeti.FGComoduleCat.exists_corestrict_iso_of_injective`: finite comodules with coefficients
  in the image of an injective coalgebra map come from the source.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_corestrict_freeOne`: the resolutions.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for comodules over finite subcoalgebras.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.free

variable (R : Type u) [CommSemiring R] (D : Type v) [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [Module.Finite R D] [Module.Projective R D] in
/-- The free comodule of rank one over a finite projective coalgebra `D`, as an object of
`FGComoduleCat`. It is the free comodule on the module `R`, and its underlying module is isomorphic
to the dual of `D`. -/
noncomputable abbrev freeOne : FGComoduleCat.{u, v, max u v} R D :=
  of (WithConv (Module.Dual R D) ⊗[R] R)

variable {R : Type u} [CommRing R]

section Cover

variable {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D] [Module.Finite R D]
  [Module.Projective R D]

/-- Every finitely generated comodule over a finite projective coalgebra is a quotient of a finite
direct sum of copies of the free comodule of rank one. -/
theorem exists_biproduct_freeOne_surjective (V : FGComoduleCat.{u, v, max u v} R D) :
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ freeOne R D) ⟶ V), Function.Surjective p := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let g (i : Fin n) : freeOne R D ⟶ V :=
    ofHom (Comodule.Hom.freeLift (LinearMap.toSpanSingleton R V (s i)))
  have hg (i : Fin n) : biproduct.desc g (biproduct.ι (fun _ ↦ freeOne R D) i (1 ⊗ₜ 1)) = s i := by
    rw [← ConcreteCategory.comp_apply, biproduct.ι_desc]
    exact (Comodule.Hom.freeLift_one_tmul _ _).trans (one_smul R (s i))
  refine ⟨n, biproduct.desc g, (LinearMap.range_eq_top (f := (biproduct.desc g).hom.toLinearMap)).mp
    (top_le_iff.mp ?_)⟩
  rw [← hs, Submodule.span_le]
  exact Set.range_subset_iff.mpr fun i ↦ ⟨_, hg i⟩

end Cover

variable {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]

/-- Let `f : D → C` be an injective map of flat coalgebras. A finitely generated flat `C`-comodule
`V` whose coaction takes values in `V ⊗ f(D)` is isomorphic to the corestriction of a finitely
generated `D`-comodule. -/
theorem exists_corestrict_iso_of_injective [Module.Flat R D] (f : D →ₗc[R] C)
    (hf : Function.Injective f) (V : FGComoduleCat.{u, w, max u v} R C) [Module.Flat R V]
    (h : ∀ v : V, Comodule.coact (R := R) (C := C) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : FGComoduleCat.{u, v, max u v} R D, Nonempty ((corestrict f).obj W ≅ V) := by
  obtain ⟨W, ⟨e⟩⟩ := ComoduleCat.exists_corestrict_iso_of_map_injective V.obj
    (Module.Flat.lTensor_preserves_injective_linearMap (M := V) _
      (TensorProduct.map_injective_of_flat_flat _ _ hf hf)) h
  have : Module.Finite R W := .equiv (ComoduleCat.isoToLinearEquiv R _ e).symm
  exact ⟨⟨W, this⟩, ⟨(ComoduleCat.isFG R C).isoMk e⟩⟩

/-- **Left resolutions by free comodules over a subcoalgebra.** Let `f : D → C` be an injective map
from a finite projective coalgebra to a flat coalgebra. A finite projective `C`-comodule `V` whose
coaction takes values in `V ⊗ f(D)` has a left resolution, in general infinite, all of whose terms
are finite direct sums of copies of one comodule: the free `D`-comodule of rank one, regarded as a
`C`-comodule along `f`. -/
theorem exists_isLeftResolution_biproduct_corestrict_freeOne [Module.Finite R D]
    [Module.Projective R D] (f : D →ₗc[R] C) (hf : Function.Injective f)
    (V : FGComoduleCat.{u, w, max u v} R C) (hV : isProjective R C V)
    (h : ∀ v : V, Comodule.coact (R := R) (C := C) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u v} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι),
        Nonempty (K.X n ≅ ⨁ fun _ : ι ↦ (corestrict f).obj (freeOne R D)) := by
  have : Module.Projective R V := (isProjective_iff V).mp hV
  obtain ⟨W, ⟨e⟩⟩ := exists_corestrict_iso_of_injective f hf V h
  have hW : isProjective R D W := (isProjective_iff W).mpr
    (.of_equiv (M := V) (ComoduleCat.isoToLinearEquiv R _ (incl.mapIso e)).symm)
  obtain ⟨K, ε, hε, hK⟩ := exists_isLeftResolution ⊤
    (fun W ↦ ∃ (ι : Type) (_ : Finite ι), Nonempty (W ≅ ⨁ fun _ : ι ↦ freeOne R D))
    (fun _ _ _ _ _ ↦ trivial)
    (fun W ⟨_, _, ⟨e⟩⟩ ↦ ⟨(isProjective R D).prop_of_iso e.symm <|
      (isProjective R D).prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦
        (isProjective_iff _).mpr inferInstance, trivial⟩)
    (fun V _ _ ↦ have ⟨n, p, hp⟩ := exists_biproduct_freeOne_surjective V
      ⟨_, ⟨Fin n, inferInstance, ⟨Iso.refl _⟩⟩, p, hp⟩) W hW trivial
  refine ⟨_, _, ComoduleCat.IsLeftResolution.comp_iso (hε.corestrict f) (incl.mapIso e),
    fun n ↦ ?_⟩
  obtain ⟨ι, _, ⟨i⟩⟩ := hK n
  exact ⟨ι, inferInstance, ⟨(corestrict f).mapIso i ≪≫ (corestrict f).mapBiproduct _⟩⟩

end TauCeti.FGComoduleCat
