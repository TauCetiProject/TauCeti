/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Hilbert90
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Equivalence
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.RingTheory.Etale.Galois

/-!
# Induced tori are Weil restrictions of the multiplicative group

Let `K` be a field. A torus over `K` is induced, that is, its geometric character lattice has a
basis permuted by the absolute Galois group, exactly when it is isomorphic to `Res_{B/K} 𝔾ₘ` for a
finite étale `K`-algebra `B`. If `B = ∏ᵢ Kᵢ` with `Kᵢ/K` finite separable field extensions, this is
the torus `∏ᵢ Res_{Kᵢ/K} 𝔾ₘ`. The algebra `B` is the one attached by Galois theory to the
permuted basis, and two tori with isomorphic character lattices are isomorphic.

Hilbert's Theorem 90 for `Res_{B/K} 𝔾ₘ` therefore holds for every induced torus `Z` over `K`: for
every field `F` over `K`, algebraic or not, and every Galois extension `M/F`, the cohomology
`H¹(Gal(M/F), Z(M))` is trivial.

## Main results

In the namespace `TauCeti.TorusCommHopfAlgCat`:

* `isInduced_multiplicativeGroupTorus`: `Res_{B/K} 𝔾ₘ` is induced.
* `isInduced_iff_exists_iso_multiplicativeGroupTorus`: a torus is induced exactly when it is
  isomorphic to some `Res_{B/K} 𝔾ₘ` with `B` finite étale.
* `IsInduced.exists_eq_inv_mul_mapValue`: every cocycle of a finite Galois extension `L/F` with
  values in the `L`-points of an induced torus is a coboundary.
* `IsInduced.subsingleton_nonabelianH1_baseChange`: the continuous cohomology of every Galois
  extension `M/F` in the `M`-points of an induced torus is trivial.

## References

* J.-L. Colliot-Thélène, J.-J. Sansuc, *La R-équivalence sur les tores*, Ann. Sci. École Norm.
  Sup. (4) 10 (1977), 175–229, §2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

public section

open CategoryTheory MulAction WithConv
open TauCeti.Algebra.WeilRestriction
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.TorusCommHopfAlgCat

universe u v w

variable {K : Type u} [Field K] {T : TorusCommHopfAlgCat K}

/-- The torus `Res_{B/K} 𝔾ₘ` of a finite étale `K`-algebra `B` is induced: the Galois group permutes
the characters given by the maps from `B` to an algebraic closure of `K`. -/
theorem isInduced_multiplicativeGroupTorus (B : Type u) [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.FormallyEtale K B] :
    (multiplicativeGroupTorus K B).IsInduced :=
  isInduced_iff.2 <| (Representation.isPermutation_ofMulAction _).of_equiv
    (multiplicativeGroupGeometricCharacterRepresentationEquiv K B)

/-- **A torus is induced exactly when it is `Res_{B/K} 𝔾ₘ` for a finite étale algebra `B`**, up to
isomorphism. -/
theorem isInduced_iff_exists_iso_multiplicativeGroupTorus :
    T.IsInduced ↔ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.Etale K B)
      (_ : Module.Finite K B), Nonempty (multiplicativeGroupTorus K B ≅ T) := by
  refine ⟨fun h ↦ ?_, fun ⟨B, _, _, _, _, ⟨e⟩⟩ ↦ (isInduced_multiplicativeGroupTorus B).of_iso e⟩
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1
    (isInduced_iff.1 h)
  have : Module.Finite ℤ (MonoidAlgebra ℤ X) := .equiv e.toLinearEquiv.symm
  have : Finite X := Module.Finite.finite_basis (MonoidAlgebra.basis X ℤ)
  -- The stabilizer of `x` is that of the character to which `e` sends the basis vector `x`.
  have hX (x : X) : IsOpen (stabilizer (Field.absoluteGaloisGroup K) x :
      Set (Field.absoluteGaloisGroup K)) := by
    convert CommHopfAlgCat.stabilizer_additiveGroupLike_isOpen (e (MonoidAlgebra.single x 1))
      using 1
    ext σ
    have hσ := e.toIntertwiningMap.isIntertwining _ _ σ (MonoidAlgebra.single x 1)
    rw [Representation.ofMulAction_single,
      CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply] at hσ
    simp only [SetLike.mem_coe, mem_stabilizer_iff]
    exact (MonoidAlgebra.single_left_injective one_ne_zero).eq_iff.symm.trans <|
      e.toLinearEquiv.injective.eq_iff.symm.trans (Eq.congr_left hσ)
  obtain ⟨B, _, _, _, _, f, hf⟩ := exists_mulActionHom_algHom_algebraicClosure_bijective hX
  refine ⟨B, _, _, inferInstance, inferInstance, nonempty_iso_iff_nonempty_equiv.2 ⟨?_⟩⟩
  exact ((multiplicativeGroupGeometricCharacterRepresentationEquiv K B).symm.trans
    (ofMulActionEquivCongr ℤ (.ofBijective f hf) (map_smul f)).symm).trans e

/-- **Hilbert 90 for induced tori.** Let `T` be an induced torus over a field `K`, `F` a field over
`K` and `L/F` a finite Galois extension. Every `1`-cocycle of `Gal(L/F)` with values in the
`L`-points of `T`, on which the Galois group acts by composition, is a coboundary. -/
theorem IsInduced.exists_eq_inv_mul_mapValue (h : T.IsInduced) {F : Type v} {L : Type w} [Field F]
    [Algebra K F] [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] [IsGalois F L] (c : Gal(L/F) → WithConv (T.obj.obj →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) =
      c γ * AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) (c δ)) :
    ∃ b : WithConv (T.obj.obj →ₐ[K] L), ∀ γ : Gal(L/F),
      c γ = b⁻¹ * AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) b := by
  obtain ⟨B, _, _, _, _, ⟨e⟩⟩ := isInduced_iff_exists_iso_multiplicativeGroupTorus.1 h
  let E := _root_.CommHopfAlgCat.ofIso ((finiteTypeCommHopfAlgProperty K).ι.mapIso
    ((torusCommHopfAlgProperty K).ι.mapIso e))
  let φ := E.mapDomainMulEquiv (A := L)
  have hφ (χ : L →ₐ[K] L) (x : WithConv (T.obj.obj →ₐ[K] L)) :
      φ (AlgHom.mapValue χ x) = AlgHom.mapValue χ (φ x) := by
    simp only [φ, BialgEquiv.mapDomainMulEquiv_apply]
    exact BialgHom.mapDomain_mapValue_apply E.toBialgHom χ x
  obtain ⟨b, hb⟩ := exists_eq_inv_mul_mapValue_multiplicativeGroup (fun γ ↦ φ (c γ))
    fun γ δ ↦ by rw [hc, map_mul, hφ]
  refine ⟨φ.symm b, fun γ ↦ φ.injective ?_⟩
  rw [hb, map_mul, map_inv, hφ, φ.apply_symm_apply]

/-- **The Galois cohomology of an induced torus is trivial**, over every field `F` over `K` and for
every Galois extension `M/F`. The group over `F` is the base change of `T`. -/
theorem IsInduced.subsingleton_nonabelianH1_baseChange (h : T.IsInduced) (F : Type v) [Field F]
    [Algebra K F] (M : Type w) [Field M] [Algebra F M] [IsGalois F M] :
    Subsingleton (NonabelianH1 Gal(M/F) (GaloisPoints F (F ⊗[K] T.obj.obj) M)) := by
  refine GaloisPoints.subsingleton_nonabelianH1_of_forall_finiteGaloisIntermediateField fun L ↦
    GaloisPoints.subsingleton_nonabelianH1_of_forall_exists_eq_inv_mul_mapValue fun c _ hc ↦ ?_
  let _ : Algebra K L := .compHom L (algebraMap K F)
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ ↦ rfl
  let φ : WithConv (F ⊗[K] T.obj.obj →ₐ[F] L) ≃* WithConv (T.obj.obj →ₐ[K] L) :=
    AlgHom.baseChangePointsMulEquiv.symm
  have hφ (γ : Gal(L/F)) (x : WithConv (F ⊗[K] T.obj.obj →ₐ[F] L)) :
      φ (AlgHom.mapValue (γ : L →ₐ[F] L) x) =
        AlgHom.mapValue (γ.restrictScalars K : L →ₐ[K] L) (φ x) :=
    AlgHom.baseChangePointsMulEquiv_symm_mapValue (γ : L →ₐ[F] L) x
  obtain ⟨b, hb⟩ := h.exists_eq_inv_mul_mapValue (fun γ ↦ φ (c γ)) fun γ δ ↦ by
    rw [hc, map_mul, hφ]
  refine ⟨φ.symm b, fun γ ↦ φ.injective ?_⟩
  rw [hb, map_mul, map_inv, hφ, φ.apply_symm_apply]

end TauCeti.TorusCommHopfAlgCat
