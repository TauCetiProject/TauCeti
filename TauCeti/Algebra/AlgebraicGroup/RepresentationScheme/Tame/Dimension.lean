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
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Tame.TwistedInertia
import TauCeti.AlgebraicGeometry.GroupAction.TwistedInertia
import TauCeti.AlgebraicGeometry.ResidueField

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
  -- Bundling the algebras and `f` in `CommAlgCat` does not change them, by definition.
  (CommHopfAlgCat.mapMulEquiv_mapValue (.of k A) (A := .of k B) (B := .of k C)
    (CommAlgCat.ofHom f) p).symm

/-- The scheme `Spec k` over itself is the unit of the schemes over `Spec k`. -/
private instance isIso_toUnit_spec : IsIso (toUnit ((Spec (.of k)).asOver (Spec (.of k)))) := by
  have : IsIso ((Spec (.of k)) ↘ (Spec (.of k))) := by
    rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id]
    infer_instance
  -- The underlying morphism of `toUnit X` is the structure morphism of `X`, by `Over.toUnit_left`.
  have : IsIso ((Over.forget _).map (toUnit ((Spec (.of k)).asOver (Spec (.of k))))) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- The structure morphism of `Spec E`, as a morphism to `Spec k` over `Spec k`. -/
private theorem toUnit_comp_inv_toUnit (E : Type u) [CommRing E] [Algebra k E] :
    toUnit ((Spec (.of E)).asOver (Spec (.of k))) ≫ inv (toUnit ((Spec (.of k)).asOver _)) =
      (Spec.map (CommRingCat.ofHom (Algebra.ofId k E).toRingHom)).asOver (Spec (.of k)) :=
  (IsIso.comp_inv_eq _).mpr (toUnit_unique _ _)

/-- A rational point of `G`, as a global point of the space of the conjugation action. -/
private noncomputable def rationalPoint (v : WithConv (A →ₐ[k] k)) :
    𝟙_ (Over (Spec (.of k))) ⟶ ConjSpace ((Spec (.of A)).asOver (Spec (.of k))) :=
  inv (toUnit ((Spec (.of k)).asOver (Spec (.of k)))) ≫ Spec.mapMulEquiv v ≫ (ConjSpace.iso _).inv

/-- The base change of a rational point to an algebra `E`. -/
private theorem toUnit_comp_rationalPoint (E : Type u) [CommRing E] [Algebra k E]
    (v : WithConv (A →ₐ[k] k)) :
    toUnit ((Spec (.of E)).asOver (Spec (.of k))) ≫ rationalPoint v =
      Spec.mapMulEquiv (AlgHom.mapValue (Algebra.ofId k E) v) ≫ (ConjSpace.iso _).inv := by
  rw [rationalPoint, ← specMap_comp_mapMulEquiv, ← toUnit_comp_inv_toUnit, Category.assoc,
    Category.assoc]

/-- If the value at `τ` of the representation attached to `φ` is `g * v * g⁻¹` for a rational point
`v`, then the orbit morphism of `v` carries `g` to the image of this representation in the space of
the conjugation action. -/
private theorem mapMulEquiv_comp_orbitMap_rationalPoint {S : Type u} [Fintype S] [DecidableEq S]
    {q : ℕ} {s : S → TameGroup q} (hs : Subgroup.closure (Set.range s) = ⊤) {E : Type u}
    [CommRing E] [Algebra k E] (φ : RepresentationAlgebra k A s →ₐ[k] E)
    {v : WithConv (A →ₐ[k] k)} {g : WithConv (A →ₐ[k] E)}
    (hg : g * AlgHom.mapValue (Algebra.ofId k E) v * g⁻¹ = homEquiv hs φ (.τ q)) :
    Spec.mapMulEquiv g ≫ orbitMap ((Spec (.of A)).asOver (Spec (.of k))) (rationalPoint v) =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of k)) ≫
        (tameIsoTwistedInertia hs).hom ≫ twistedInertia.toSpace _ _ := by
  have hx : Spec.mapMulEquiv g * Spec.mapMulEquiv (AlgHom.mapValue (Algebra.ofId k E) v) *
      (Spec.mapMulEquiv g)⁻¹ = Spec.mapMulEquiv (homEquiv hs φ (.τ q)) := by
    simp only [← map_mul, ← map_inv, hg]
  have hφ : (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of k)) ≫
      Spec.mapMulEquiv (universalHom k A hs (.τ q)) = Spec.mapMulEquiv (homEquiv hs φ (.τ q)) := by
    rw [specMap_comp_mapMulEquiv, homEquiv_apply, MonoidHom.comp_apply]
  simp only [comp_orbitMap, toUnit_comp_rationalPoint, ConjSpace.smul_iso_inv, hx,
    tameIsoTwistedInertia_hom_toSpace, reassoc_of% hφ]

/-- The dimension bound, for a generating family in the universe of the base field. The schemes in
the proof are all in this universe. -/
private theorem ringKrullDim_le_of_small {S : Type u} [DecidableEq S] {q : ℕ} {s : S → TameGroup q}
    (hs : Subgroup.closure (Set.range s) = ⊤) [Finite S] [Algebra.FiniteType k A]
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
    obtain ⟨E, _, _, _, φ, hφ⟩ := Spec.exists_forall_specMap_apply_eq k P
    let z : Spec (.of E) := (⊥ : PrimeSpectrum E)
    obtain rfl := hφ z
    -- The geometric point `z` is a pair `(ρ F, ρ τ)`, and `ρ τ = g * v * g⁻¹`.
    let ρ := homEquiv (k := k) (A := A) hs φ
    obtain ⟨v, hv⟩ := h E _ _ (TameGroup.map_arithFrob_mul_map_τ_mul_inv ρ)
    obtain ⟨g, hg⟩ := isConj_iff.mp hv
    have ht := mapMulEquiv_comp_orbitMap_rationalPoint hs φ hg
    exact ⟨v, (SchemeAction.mem_orbit ..).mpr
      ⟨(Spec.mapMulEquiv g).left z, congr($(congrArg CommaMorphism.left ht) z)⟩⟩)
  have hi := ((Over.forget _).mapIso i).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  -- The underlying spaces of the two schemes are the prime spectra.
  have h' : topologicalKrullDim (PrimeSpectrum (RepresentationAlgebra k A s)) ≤
      topologicalKrullDim (PrimeSpectrum A) := hi.trans_le key
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using h'

/-- **The dimension of the representation scheme of the tame group.** Let `G = Spec A` be an affine
group scheme of finite type over a field `k`. Suppose that, for each algebraically closed extension
`E` of `k`, each `x` in `G(E)` that is conjugate to `x ^ q` is conjugate to a point of `G(k)`. Then
the scheme of homomorphisms from the tame group to `G` has dimension at most the dimension of
`G`. -/
theorem ringKrullDim_representationAlgebra_tameGroup_le {S : Type*} [Finite S] [DecidableEq S]
    {q : ℕ} {s : S → TameGroup q} (hs : Subgroup.closure (Set.range s) = ⊤)
    [Algebra.FiniteType k A]
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] (y x : WithConv (A →ₐ[k] E)),
      y * x * y⁻¹ = x ^ q → ∃ v : WithConv (A →ₐ[k] k),
        IsConj (AlgHom.mapValue (Algebra.ofId k E) v) x) :
    ringKrullDim (RepresentationAlgebra k A s) ≤ ringKrullDim A := by
  cases nonempty_fintype S
  let t (b : ULift.{u} Bool) : TameGroup q := cond b.down (.arithFrob q) (.τ q)
  have ht : Subgroup.closure (Set.range t) = ⊤ := by
    rw [← TameGroup.closure_τ_arithFrob]
    exact congrArg _ <| (Equiv.ulift.surjective.range_comp
      fun b ↦ cond b (TameGroup.arithFrob q) (TameGroup.τ q)).trans (Bool.range_eq _)
  exact (ringKrullDim_eq_of_ringEquiv (equivOfGenerators hs ht).toRingEquiv).trans_le
    (ringKrullDim_le_of_small ht h)

end RepresentationScheme

end TauCeti
