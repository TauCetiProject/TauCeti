/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Free
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage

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

* `CoalgHom.exists_isLeftResolution_biproduct_corestrict_freeOne`: the resolutions.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for comodules over finite subcoalgebras.
-/

public section

open CategoryTheory Limits

open TauCeti TauCeti.FGComoduleCat

namespace CoalgHom

universe u v w

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]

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
  obtain ⟨W, ⟨e⟩⟩ := f.exists_corestrict_iso_of_injective hf V h
  -- Corestriction keeps the underlying module (`corestrict_obj_coe`), so `e` gives a linear
  -- equivalence between `W` and `V`.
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
  have hεe : IsLeftResolution (K := ((corestrict f).mapHomologicalComplex _).obj K)
      ((corestrict f).map ε ≫ e.hom) := by
    rw [IsLeftResolution, Functor.map_comp]
    exact ComoduleCat.IsLeftResolution.comp_iso (hε.corestrict f) (incl.mapIso e)
  refine ⟨_, _, hεe, fun n ↦ ?_⟩
  obtain ⟨ι, _, ⟨i⟩⟩ := hK n
  -- The `n`-th term of the corestricted complex is the corestriction of `K.X n`.
  exact ⟨ι, inferInstance, ⟨(corestrict f).mapIso i ≪≫ (corestrict f).mapBiproduct _⟩⟩

end CoalgHom
