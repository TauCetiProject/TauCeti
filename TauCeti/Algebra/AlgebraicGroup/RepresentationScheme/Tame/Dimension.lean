/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
public import TauCeti.GroupTheory.SpecificGroups.TameGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Tame.TwistedInertia
import TauCeti.AlgebraicGeometry.GroupAction.TwistedInertia

/-!
# The dimension of the scheme of representations of the tame group

Let `G` be an affine group scheme of finite type over a field `k`, and let `q` be a natural number.
The representation scheme of the tame group `⟨τ, F | F * τ * F⁻¹ = τ ^ q⟩` is the scheme of pairs
`(y, x)` in `G × G` with `y * x * y⁻¹ = x ^ q`. This file bounds its dimension by the dimension of
`G`, if the elements `x` that occur in such pairs are conjugate to rational points. The hypothesis
concerns only points with values in algebraically closed fields.

The bound is the one for the twisted inertia of the power map
(`TauCeti.topologicalKrullDim_twistedInertia_le`). A scheme point of the representation scheme is
the image of a geometric point `(y, x)`. If `x = g * v * g⁻¹` for a rational point `v`, then the
image of `x` is in the orbit of `v`.

## Main declarations

* `TauCeti.RepresentationScheme.ringKrullDim_representationAlgebra_tameGroup_le`: the bound.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory WithConv AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti

namespace RepresentationScheme

universe u

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [_root_.HopfAlgebra k A]

/-- The morphism of spectra attached to an algebra homomorphism acts on points by change of the
value algebra. -/
private theorem specMap_comp_mapMulEquiv {B C : Type u} [CommRing B] [CommRing C] [Algebra k B]
    [Algebra k C] (f : B →ₐ[k] C) (p : WithConv (A →ₐ[k] B)) :
    (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (.of k)) ≫ Spec.mapMulEquiv p =
      Spec.mapMulEquiv (AlgHom.mapValue f p) :=
  (CommHopfAlgCat.mapMulEquiv_mapValue (.of k A) (A := .of k B) (B := .of k C)
    (CommAlgCat.ofHom f) p).symm

/-- A rational point of `G`, as a global point of the space of the conjugation action. -/
private noncomputable def rationalPoint (v : WithConv (A →ₐ[k] k)) :
    𝟙_ (Over (Spec (.of k))) ⟶ ConjSpace ((Spec (.of A)).asOver (Spec (.of k))) :=
  Over.homMk (V := (Spec (.of k)).asOver (Spec (.of k))) (𝟙 (Spec (.of k)))
      ((Category.id_comp _).trans (Spec.map_id _)) ≫
    Spec.mapMulEquiv v ≫ (ConjSpace.iso _).inv

/-- The base change of a rational point to an algebra `E`. -/
private theorem toUnit_comp_rationalPoint (E : Type u) [CommRing E] [Algebra k E]
    (v : WithConv (A →ₐ[k] k)) :
    toUnit ((Spec (.of E)).asOver (Spec (.of k))) ≫ rationalPoint v =
      Spec.mapMulEquiv (AlgHom.mapValue (Algebra.ofId k E) v) ≫ (ConjSpace.iso _).inv := by
  rw [rationalPoint, ← specMap_comp_mapMulEquiv, Category.assoc, ← Category.assoc]
  congr 1

/-- Each point `P` of the spectrum of a `k`-algebra `B` is the image of the point of the spectrum of
an algebraically closed field. -/
private theorem exists_specMap_apply_eq {B : Type u} [CommRing B] [Algebra k B]
    (P : ((Spec (.of B)).asOver (Spec (.of k))).left) :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra k E) (φ : B →ₐ[k] E)
      (z : ((Spec (.of E)).asOver (Spec (.of k))).left),
      ((Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of k))).left z = P := by
  let P' : PrimeSpectrum B := P
  let E := AlgebraicClosure P'.asIdeal.ResidueField
  refine ⟨E, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom k B E,
    (⊥ : PrimeSpectrum E), PrimeSpectrum.ext ?_⟩
  -- The ideal of the image is the preimage of `⊥`, which is the kernel.
  change RingHom.ker (algebraMap B E) = P'.asIdeal
  rw [IsScalarTower.algebraMap_eq _ P'.asIdeal.ResidueField E,
    RingHom.ker_comp_of_injective _ (algebraMap P'.asIdeal.ResidueField E).injective,
    Ideal.ker_algebraMap_residueField]

variable {S : Type u} [DecidableEq S] {q : ℕ} {s : S → TameGroup q}
  (hs : Subgroup.closure (Set.range s) = ⊤)

include hs in
/-- **The dimension of the representation scheme of the tame group.** Let `G = Spec A` be an affine
group scheme of finite type over a field `k`. Suppose that, for each algebraically closed extension
`E` of `k`, each `x` in `G(E)` that is conjugate to `x ^ q` is conjugate to a point of `G(k)`. Then
the scheme of homomorphisms from the tame group to `G` has dimension at most the dimension of
`G`. -/
theorem ringKrullDim_representationAlgebra_tameGroup_le [Finite S] [Algebra.FiniteType k A]
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] (y x : WithConv (A →ₐ[k] E)),
      y * x * y⁻¹ = x ^ q → ∃ v : WithConv (A →ₐ[k] k),
        IsConj (AlgHom.mapValue (Algebra.ofId k E) v) x) :
    ringKrullDim (RepresentationAlgebra k A s) ≤ ringKrullDim A := by
  cases nonempty_fintype S
  let G := (Spec (.of A)).asOver (Spec (.of k))
  have : LocallyOfFiniteType G.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (ConjSpace G).hom := by
    rw [← Over.w (ConjSpace.iso G).hom]
    infer_instance
  let i := tameIsoTwistedInertia (R := k) (A := A) hs
  have key := topologicalKrullDim_twistedInertia_le G (ConjSpace.pow G q) rationalPoint (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨P, rfl⟩ := (Scheme.Hom.surjective i.hom.left) p
    obtain ⟨E, _, _, _, φ, z, rfl⟩ := exists_specMap_apply_eq P
    -- The geometric point `z` is a pair `(ρ F, ρ τ)`, and `ρ τ = g * v * g⁻¹`.
    let ρ := homEquiv (k := k) (A := A) hs φ
    obtain ⟨v, hv⟩ := h E _ _ (TameGroup.map_arithFrob_mul_map_τ_mul_inv ρ)
    obtain ⟨g, hg⟩ := isConj_iff.mp hv
    have ht : Spec.mapMulEquiv g ≫ orbitMap G (rationalPoint v) =
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of k)) ≫ i.hom ≫
          twistedInertia.toSpace G _ := by
      rw [comp_orbitMap, toUnit_comp_rationalPoint, ConjSpace.smul_iso_inv, ← map_mul, ← map_inv,
        ← map_mul, hg, tameIsoTwistedInertia_hom_toSpace, ← Category.assoc,
        specMap_comp_mapMulEquiv]
      simp [ρ, homEquiv_apply]
    exact ⟨v, (SchemeAction.mem_orbit ..).mpr
      ⟨(Spec.mapMulEquiv g).left z, congr($(congrArg CommaMorphism.left ht) z)⟩⟩)
  have hi := ((Over.forget _).mapIso i).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  -- The underlying spaces of the two schemes are the prime spectra.
  have h' : topologicalKrullDim (PrimeSpectrum (RepresentationAlgebra k A s)) ≤
      topologicalKrullDim (PrimeSpectrum A) := hi.trans_le key
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using h'

end RepresentationScheme

end TauCeti
