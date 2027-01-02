/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torsor.Comodule
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.SpreadingOut

/-!
# Points of generic affine torsors over henselian rings with finite residue field

Let `𝓖 = Spec 𝓗` be a smooth affine group scheme with connected fibres over a ring `R`, let `K` be a
localization of `R`, and let `A` be the coordinate algebra of a torsor over `K` under the generic
fibre `G = 𝓖_K`. This file shows that there is a denominator `f` such that the torsor has a point
over every `K`-algebra `L` receiving a map from a henselian local `R`-algebra `O` with finite
residue field in which `f` is invertible.

This is the statement `TauCeti.GroupScheme.exists_mem_forall_exists_comp_hom_eq` for torsors of
schemes, translated to coordinate algebras by `TauCeti.ComoduleAlgebra.isTorsor_specModObjOver_iff`.

## Main results

* `TauCeti.ComoduleAlgebra.IsTorsor.exists_mem_forall_nonempty_algHom`: the existence of `f`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* B. Poonen, *Rational points on varieties*, Graduate Studies in Mathematics 186 (2017), Chapter 6.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry IsLocalRing
open scoped TensorProduct

universe u

namespace TauCeti.ComoduleAlgebra.IsTorsor

/-- **Points of a generic affine torsor over henselian rings with finite residue field.** Let `K` be
the localization of `R` at a submonoid `M`, let `Spec 𝓗` be a smooth affine group scheme over `R`
with connected fibres, and let `A` be a torsor over `K` under its generic fibre `Spec H`. Then there
is an `f` in `M` such that `A` has a point over `L` for every `K`-algebra `L` and every henselian
local `R`-algebra `O` with finite residue field mapping to `L` in which `f` is invertible. -/
theorem exists_mem_forall_nonempty_algHom {R K 𝓗 H A : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [CommRing 𝓗] [HopfAlgebra R 𝓗] [CommRing H] [HopfAlgebra K H] [CommRing A]
    [Algebra K A] [ComoduleAlgebra K H A] (hA : IsTorsor K H K A) (M : Submonoid R)
    [IsLocalization M K] (e : K ⊗[R] 𝓗 ≃ₐc[K] H) [Algebra.Smooth R 𝓗]
    (h𝓗 : ∀ p : PrimeSpectrum R, ConnectedSpace (PrimeSpectrum (p.asIdeal.Fiber 𝓗))) :
    ∃ f ∈ M, ∀ (O L : Type u) [CommRing O] [HenselianLocalRing O] [Finite (ResidueField O)]
      [CommRing L] [Algebra R O] [Algebra R L] [Algebra K L] [Algebra O L] [IsScalarTower R K L]
      [IsScalarTower R O L], IsUnit (algebraMap R O f) → Nonempty (A →ₐ[K] L) := by
  have : Algebra.Smooth K H := .of_equiv e.toAlgEquiv
  let G := (hopfSpec (.of R)).obj (op (.of R 𝓗))
  have : Smooth G.X.hom := (smoothAffineGroupSchemeProperty_iff _ _).1
    ((algebraSmooth_iff_smooth_hopfSpec R _).1 ((smoothCommHopfAlgProperty_iff _).2 ‹_›))
  have : IsAffineHom G.X.hom := (morphismProperty_hopfSpec_obj_X_hom_iff R @IsAffineHom _).2
    inferInstance
  have : ∀ x, ConnectedSpace (G.X.hom.fiber x) := by
    refine (morphismProperty_hopfSpec_obj_X_hom_iff R
      (fun _ _ f ↦ ∀ x, ConnectedSpace (f.fiber x)) _).2 fun x ↦ ?_
    -- On points, the spectrum of `R → 𝓗` is `PrimeSpectrum.comap`.
    let e₁ : (Spec.algebraMap R 𝓗).fiber x ≃ₜ PrimeSpectrum.comap (algebraMap R 𝓗) ⁻¹' {x} :=
      (Spec.algebraMap R 𝓗).fiberHomeo x
    exact (e₁.trans (PrimeSpectrum.preimageHomeomorphFiber R 𝓗 x)).connectedSpace_iff.2 (h𝓗 x)
  -- `Spec A` is a torsor under the base change of `Spec H` along the identity of `Spec K`, which is
  -- isomorphic to the base change of `G`.
  let eG : GroupScheme.hopfSpecOver H (Spec.algebraMap K K) ≅
      GroupScheme.hopfSpecOver 𝓗 (Spec.algebraMap R K) :=
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (.of K H) ≪≫ (hopfSpec (.of K)).mapIso
      (CommHopfAlgCat.isoMk (e.trans (Bialgebra.TensorProduct.lid K H).symm)).op ≪≫
        (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (.of R 𝓗)).symm
  let _ := specModObjOver K H K A hA.algebraMap_mem
  obtain ⟨_, -, hX⟩ :=
    ((isTorsor_specModObjOver_iff K H K A hA.algebraMap_mem).2 hA).exists_modObj_of_iso eG
  obtain ⟨f, hf, h⟩ := GroupScheme.exists_mem_forall_exists_comp_hom_eq M (G := G) hX
  refine ⟨f, hf, fun O L _ _ _ _ _ _ _ _ _ _ hO ↦ ?_⟩
  obtain ⟨s, hs⟩ := h O L hO
  have hs' : CommRingCat.ofHom (algebraMap K A) ≫ Spec.preimage s =
      CommRingCat.ofHom (algebraMap K L) :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact hs)
  exact ⟨{ (Spec.preimage s).hom with commutes' := fun r ↦ congr($(hs').hom r) }⟩

end TauCeti.ComoduleAlgebra.IsTorsor
