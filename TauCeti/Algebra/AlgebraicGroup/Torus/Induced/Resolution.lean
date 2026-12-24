/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Equivalence
import TauCeti.RepresentationTheory.GaloisLattice.PermutationResolution
import TauCeti.RepresentationTheory.Intertwining

/-!
# Resolutions of tori by induced tori

Let `T` be a torus over a field `k`. There is a short exact sequence of tori
`1 → Z → R → T → 1` in which `R` is induced. The absolute Galois group acts on the characters of
`R` through the quotient by which it acts on the characters of `T`. In this sense `R` is split by
every extension that splits `T`.

The sequence comes from the lattice of cocharacters `X_*(T)`: a finite Galois-stable set `S` of
generators gives a surjection `ℤ[S] → X_*(T)` of Galois lattices, whose kernel is a Galois lattice
as well, and Galois lattices are the cocharacter lattices of tori. No Weil restriction is used.

## Main results

* `TauCeti.TorusCommHopfAlgCat.exists_isShortExact_isInduced`: the resolution.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  proof of Lemma 2.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

open MultiplicativeTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- A morphism of tori inducing `g : B ⟶ A` on cocharacters, up to identifications of `A` and `B`
with cocharacter lattices, gives a commutative square of linear maps. -/
private theorem comp_equivOfIso_toLinearMap {S S' : TorusCommHopfAlgCat k}
    {A B : Rep.{u} ℤ (Field.absoluteGaloisGroup k)} (e : cocharacterLatticeRepresentation S ≅ A)
    (e' : cocharacterLatticeRepresentation S' ≅ B) (f : S ⟶ S') (g : B ⟶ A)
    (h : cocharacterLatticeRepresentationMap f = e'.hom ≫ g ≫ e.inv) :
    g.hom.toLinearMap ∘ₗ (Representation.equivOfIso e').toLinearEquiv.toLinearMap =
      (Representation.equivOfIso e).toLinearEquiv.toLinearMap ∘ₗ
        cocharacterMap (toMultiplicativeTypeMap f) := by
  have h' : e'.hom ≫ g = cocharacterLatticeRepresentationMap f ≫ e.hom := by simp [h]
  exact LinearMap.ext fun y ↦ (congrArg (fun q ↦ q.hom y) h').trans
    (congrArg e.hom.hom (cocharacterLatticeRepresentationMap_hom_apply f y))

/-- **Resolution of a torus by an induced torus.** Every torus `T` over a field lies in a short
exact sequence of tori `1 → Z → R → T → 1` with `R` induced, such that every element of the
absolute Galois group acting trivially on the characters of `T` acts trivially on the characters of
`R`. -/
theorem exists_isShortExact_isInduced (T : TorusCommHopfAlgCat k) :
    ∃ (R Z : TorusCommHopfAlgCat k) (p : T ⟶ R) (i : R ⟶ Z),
      CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom ∧ R.IsInduced ∧
        ∀ σ : Field.absoluteGaloisGroup k,
          (∀ χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj, σ • χ = χ) →
            ∀ χ : CommHopfAlgCat.geometricCharacterGroup R.obj.obj, σ • χ = χ := by
  let M := (cocharacterLatticeFunctor (k := k)).obj (Opposite.op T)
  obtain ⟨P, N, j, f, hP, hker, hj, hjf, hf⟩ := GaloisLatticeCat.exists_isPermutation_exact M
  -- Realize `P` and `N` as cocharacter lattices of tori, and `f` and `j` by morphisms of tori.
  obtain ⟨R, ⟨eR⟩⟩ := exists_cocharacterLatticeRepresentation_iso P
  obtain ⟨Z, ⟨eZ⟩⟩ := exists_cocharacterLatticeRepresentation_iso N
  let eT : cocharacterLatticeRepresentation T ≅ M.obj :=
    (eqToIso (cocharacterLatticeFunctor_obj_obj (Opposite.op T))).symm
  obtain ⟨p, hp⟩ :=
    cocharacterLatticeRepresentationMap_surjective (eR.hom ≫ f.hom ≫ eT.inv)
  obtain ⟨i, hi⟩ :=
    cocharacterLatticeRepresentationMap_surjective (eZ.hom ≫ j.hom ≫ eR.inv)
  let lT := Representation.equivOfIso eT
  let lR := Representation.equivOfIso eR
  let lZ := Representation.equivOfIso eZ
  have hp' := comp_equivOfIso_toLinearMap eT eR p f.hom hp
  have hi' := comp_equivOfIso_toLinearMap eR eZ i j.hom hi
  refine ⟨R, Z, p, i, (isShortExact_iff_cocharacterMap p i).2 ⟨?_, ?_, ?_⟩,
    isInduced_iff_isPermutation_cocharacterGaloisRepresentation.2 (hP.of_equiv lR.symm),
    fun σ hσ ↦ (forall_smul_cocharacter_eq_iff R σ).1 fun y ↦ ?_⟩
  · have h : lR.toLinearEquiv ∘ cocharacterMap (toMultiplicativeTypeMap i) =
        j.hom.hom ∘ lZ.toLinearEquiv := congrArg DFunLike.coe hi'.symm
    exact .of_comp (f := lR.toLinearEquiv) (h ▸ hj.comp lZ.toLinearEquiv.injective)
  · exact (Function.Exact.iff_of_ladder_linearEquiv hi' hp').1 hjf
  · have h : lT.toLinearEquiv ∘ cocharacterMap (toMultiplicativeTypeMap p) =
        f.hom.hom ∘ lR.toLinearEquiv := congrArg DFunLike.coe hp'.symm
    exact .of_comp_left (f := lT.toLinearEquiv) (h ▸ hf.comp lR.toLinearEquiv.surjective)
      lT.toLinearEquiv.injective
  · have hT : σ ∈ (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T)).ker :=
      LinearMap.ext fun z ↦ (cocharacterLattice_smul_def _ σ z).symm.trans
        ((forall_smul_cocharacter_eq_iff T σ).2 hσ z)
    have hR : σ ∈ (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat R)).ker :=
      lR.ker_eq.ge (hker (lT.ker_eq.le hT))
    exact (cocharacterLattice_smul_def _ σ y).trans
      (LinearMap.congr_fun (MonoidHom.mem_ker.1 hR) y)

end TauCeti.TorusCommHopfAlgCat
