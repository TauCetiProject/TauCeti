/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FrobeniusTorsor.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree

/-!
# The torsor with a Frobenius of a loop element

Let `G = Spec H` be a flat affine group over `k`, let `σ` be an endomorphism of a commutative
`k`-algebra `L`, and let `b ∈ G(L)`. The trivial `G`-torsor over `L` carries the Frobenius `bσ`: the
isomorphism `σ^* G_L = G_L → G_L` is the left translation by `b`. On the coordinate ring `L ⊗[k] H`,
where the inverse isomorphism is used, the Frobenius is `l ⊗ h ↦ ∑ σ l * b⁻¹ h₁ ⊗ h₂`.

An isomorphism from the torsor of `b` to that of `c` is the left translation by an element `g` with
`g * b * (σ g)⁻¹ = c`. So the torsors with a Frobenius whose torsor is trivial form the groupoid of
`σ`-twisted conjugation on `G(L)`, and their isomorphism classes are the `σ`-conjugacy classes.
For the Frobenius `σ` of the completed maximal unramified extension of a local field, this is
Kottwitz's set `B(G)`.

## Main definitions

* `TauCeti.FrobeniusTorsor.ofPoint σ b`: the trivial torsor with the Frobenius `bσ`.
* `TauCeti.FrobeniusTorsor.ofPointEquiv σ b`: its coordinate ring is `L ⊗[k] H`.
* `TauCeti.FrobeniusTorsor.ofPointHom`: the left translation by an element that conjugates `b` to
  `c`.
* `TauCeti.FrobeniusTorsor.ofPointFunctor H σ`: the functor from the groupoid of twisted
  conjugation to that of torsors with a Frobenius.

## Main results

* `TauCeti.FrobeniusTorsor.frob_ofPointEquiv`: the formula for the Frobenius.
* `TauCeti.FrobeniusTorsor.ofPointFunctor` is fully faithful.
* `TauCeti.FrobeniusTorsor.nonempty_iso_ofPoint_iff`: the torsors of `b` and `c` are isomorphic if
  and only if `b` and `c` are `σ`-conjugate.
* `TauCeti.FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff`: a torsor with a Frobenius comes from
  an element of `G(L)` if and only if the torsor has a section over `L`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §I.2.
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (productMap)
open scoped TensorProduct

namespace TauCeti.FrobeniusTorsor

universe u v w

variable {k : Type w} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {L : Type u} [CommRing L] [Algebra k L]

open ComoduleAlgebra (cofree cofreeCounit cofreeCounit_algebraMap cofreeLift
  cofreeLift_productMap_algebraMap cofreeLift_productMap_comp cofreeLift_productMap_injective
  cofreeLift_productMap_one)
open MonoidHom.TwistedConjGroupoid (objEquiv conjugator conjugator_mul_mul_inv conjugator_homMk
  conjugator_id conjugator_comp homMk isIsomorphic_objEquiv_iff)

attribute [local instance] cofree

/-- The translation by `g` commutes with the Frobenii `cσ` and `bσ` if and only if `g` conjugates
`b` to `c`. -/
private theorem cofreeLift_comp_eq_iff (σ : L →ₐ[k] L) (b c g : WithConv (H →ₐ[k] L)) :
    (cofreeLift H (productMap (AlgHom.id k L) g.ofConv)).comp
        (cofreeLift H (productMap σ (c⁻¹).ofConv)) =
      (cofreeLift H (productMap σ (b⁻¹).ofConv)).comp
        (cofreeLift H (productMap (AlgHom.id k L) g.ofConv)) ↔
      g * b * (AlgHom.mapValue σ g)⁻¹ = c := by
  rw [cofreeLift_productMap_comp, cofreeLift_productMap_comp, AlgHom.id_comp, AlgHom.comp_id,
    (cofreeLift_productMap_injective σ).eq_iff, AlgHom.mapValue_id, MonoidHom.id_apply,
    inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, mul_inv_eq_iff_eq_mul]

/-! ### The torsor of a loop element -/

variable [Module.Flat k H] (σ : L →ₐ[k] L)

section OfPoint

/-- **The trivial torsor with the Frobenius `bσ`**, for a loop element `b ∈ G(L)`. Its coordinate
ring is `L ⊗[k] H`, by `TauCeti.FrobeniusTorsor.ofPointEquiv`. -/
noncomputable def ofPoint (b : WithConv (H →ₐ[k] L)) : FrobeniusTorsor H σ where
  carrier := L ⊗[k] H
  isTorsor := ComoduleAlgebra.isTorsor_cofree k H L
  frob := cofreeLift H (productMap σ (b⁻¹).ofConv)
  frob_algebraMap := cofreeLift_productMap_algebraMap σ (b⁻¹).ofConv
  coact_frob := ComoduleAlgebra.coact_cofreeLift _

/-- The coordinate ring of the torsor of a loop element is `L ⊗[k] H`. -/
noncomputable def ofPointEquiv (b : WithConv (H →ₐ[k] L)) :
    L ⊗[k] H ≃ₐ[L] (ofPoint σ b).carrier :=
  AlgEquiv.refl

/-- The group acts on the torsor of a loop element by right translation. -/
theorem coact_ofPointEquiv (b : WithConv (H →ₐ[k] L)) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (ofPointEquiv σ b x) =
      Algebra.TensorProduct.map ((ofPointEquiv σ b).toAlgHom.restrictScalars k) (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) x) :=
  (DFunLike.congr_fun (Algebra.TensorProduct.map_id (R := k) (S := k) (A := L ⊗[k] H) (B := H))
    (Comodule.coact (R := k) (C := H) x)).symm

/-- The Frobenius of the torsor of `b` is `l ⊗ h ↦ ∑ σ l * b⁻¹ h₁ ⊗ h₂`. -/
@[simp]
theorem frob_ofPointEquiv (b : WithConv (H →ₐ[k] L)) (x : L ⊗[k] H) :
    (ofPoint σ b).frob (ofPointEquiv σ b x) =
      ofPointEquiv σ b (cofreeLift H (productMap σ (b⁻¹).ofConv) x) :=
  (rfl)

variable {σ}

/-- The map from the torsor of `b` to that of `c` given by an element `g` with
`g * b * (σ g)⁻¹ = c`, the left translation by `g`. -/
noncomputable def ofPointHom {b c : WithConv (H →ₐ[k] L)} (g : WithConv (H →ₐ[k] L))
    (hg : g * b * (AlgHom.mapValue σ g)⁻¹ = c) : ofPoint σ b ⟶ ofPoint σ c where
  comorphism :=
    { toAlgHom := cofreeLift H (productMap (AlgHom.id k L) g.ofConv)
      map_algebraMap := cofreeLift_productMap_algebraMap (AlgHom.id k L) g.ofConv
      coact_map := ComoduleAlgebra.coact_cofreeLift _
      map_frob := DFunLike.congr_fun ((cofreeLift_comp_eq_iff σ b c g).2 hg) }

/-- On coordinate rings, the left translation by `g` is `l ⊗ h ↦ ∑ l * g h₁ ⊗ h₂`. -/
@[simp]
theorem comorphism_ofPointHom {b c : WithConv (H →ₐ[k] L)} (g : WithConv (H →ₐ[k] L))
    (hg : g * b * (AlgHom.mapValue σ g)⁻¹ = c) (x : L ⊗[k] H) :
    (ofPointHom g hg).comorphism.toAlgHom (ofPointEquiv σ c x) =
      ofPointEquiv σ b (cofreeLift H (productMap (AlgHom.id k L) g.ofConv) x) :=
  (rfl)

/-- Every map between torsors of loop elements is the left translation by exactly one element. -/
theorem existsUnique_eq_ofPointHom {b c : WithConv (H →ₐ[k] L)} (f : ofPoint σ b ⟶ ofPoint σ c) :
    ∃! g : WithConv (H →ₐ[k] L), ∃ hg, f = ofPointHom g hg := by
  let φ : L ⊗[k] H →ₐ[k] L ⊗[k] H := f.comorphism.toAlgHom
  have hleft : ((cofreeCounit k H L).comp φ).comp Algebra.TensorProduct.includeLeft =
      AlgHom.id k L := AlgHom.ext fun l ↦
    (congrArg _ (f.comorphism.map_algebraMap l)).trans (cofreeCounit_algebraMap l)
  obtain ⟨g, hφ⟩ : ∃ g : WithConv (H →ₐ[k] L),
      φ = cofreeLift H (productMap (AlgHom.id k L) g.ofConv) := by
    refine ⟨toConv (((cofreeCounit k H L).comp φ).comp Algebra.TensorProduct.includeRight), ?_⟩
    rw [ofConv_toConv, ← hleft, AlgHom.productMap_comp_includeLeft_includeRight]
    exact (ComoduleAlgebra.cofreeLift_cofreeCounit_comp φ f.comorphism.coact_map).symm
  have hg : g * b * (AlgHom.mapValue σ g)⁻¹ = c := by
    rw [← cofreeLift_comp_eq_iff, ← hφ]
    exact AlgHom.ext f.comorphism.map_frob
  refine ⟨g, ⟨hg, hom_ext (DFunLike.congr_fun hφ)⟩, ?_⟩
  rintro g' ⟨hg', h⟩
  refine cofreeLift_productMap_injective (AlgHom.id k L) (Eq.trans ?_ hφ)
  exact (congrArg (fun f ↦ f.comorphism.toAlgHom) h).symm

end OfPoint

variable (H) in
/-- **The torsors of loop elements, as a functor** from the groupoid of `σ`-twisted conjugation on
`G(L)`. It sends an element `g` with `g * b * (σ g)⁻¹ = c` to the left translation by `g`. -/
@[expose, simps]
noncomputable def ofPointFunctor : σ.TwistedConjGroupoid H ⥤ FrobeniusTorsor H σ where
  obj a := ofPoint σ ((objEquiv _).symm a)
  map f := ofPointHom (conjugator f) (conjugator_mul_mul_inv f)
  map_id a := hom_ext <| DFunLike.congr_fun <| by
    rw [comorphism_id, SemilinearHom.toAlgHom_id]
    exact (congrArg (fun g ↦ cofreeLift H (productMap (AlgHom.id k L) (ofConv g)))
      (conjugator_id a)).trans (cofreeLift_productMap_one k H L)
  map_comp f f' := hom_ext <| DFunLike.congr_fun <| by
    rw [comorphism_comp, SemilinearHom.toAlgHom_comp]
    refine Eq.trans ?_ (cofreeLift_productMap_comp (AlgHom.id k L) (AlgHom.id k L)
      (conjugator f') (conjugator f)).symm
    rw [AlgHom.mapValue_id, MonoidHom.id_apply, AlgHom.id_comp, ← conjugator_comp]
    -- By definition, the map of coordinate rings of `ofPointHom g` is the translation by `g`.
    rfl

/-- An element of `G(L)` is determined by its left translation. -/
instance : (ofPointFunctor H σ).Faithful where
  map_injective {a b f f'} h := by
    obtain ⟨g, -, hg⟩ := existsUnique_eq_ofPointHom ((ofPointFunctor H σ).map f)
    exact MonoidHom.TwistedConjGroupoid.hom_ext
      ((hg _ ⟨conjugator_mul_mul_inv f, rfl⟩).trans (hg _ ⟨conjugator_mul_mul_inv f', h⟩).symm)

/-- Every map between torsors of loop elements is a left translation. -/
instance : (ofPointFunctor H σ).Full where
  map_surjective {a b} f := by
    obtain ⟨g, ⟨hg, rfl⟩, -⟩ := existsUnique_eq_ofPointHom f
    let u : a ⟶ b := eqToHom ((objEquiv _).apply_symm_apply a).symm ≫ homMk g hg ≫
      eqToHom ((objEquiv _).apply_symm_apply b)
    have hu : conjugator u = g := by simp [u]
    exact ⟨u, hom_ext <| DFunLike.congr_fun <|
      congrArg (fun g ↦ cofreeLift H (productMap (AlgHom.id k L) (ofConv g))) hu⟩

variable {σ}

/-- **Isomorphism classes of torsors of loop elements.** The torsors of `b` and `c` are isomorphic
if and only if `b` and `c` are `σ`-conjugate. -/
theorem nonempty_iso_ofPoint_iff {b c : WithConv (H →ₐ[k] L)} :
    Nonempty (ofPoint σ b ≅ ofPoint σ c) ↔
      MonoidHom.TwistedConjClasses.mk (AlgHom.mapValue σ) b =
        MonoidHom.TwistedConjClasses.mk (AlgHom.mapValue σ) c := by
  rw [← MonoidHom.TwistedConjGroupoid.nonempty_hom_iff]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_eq_ofPointHom e.hom
    exact ⟨homMk g hg⟩
  · exact ⟨asIso (ofPointHom (conjugator f) (by simpa using conjugator_mul_mul_inv f))⟩

/-- **The torsors that come from loop elements.** A torsor with a Frobenius is isomorphic to that of
an element of `G(L)` if and only if the torsor has a section over `L`. -/
theorem exists_nonempty_iso_ofPoint_iff (P : FrobeniusTorsor H σ) :
    (∃ b, Nonempty (P ≅ ofPoint σ b)) ↔ Nonempty (P.carrier →ₐ[L] L) := by
  refine ⟨fun ⟨b, ⟨e⟩⟩ ↦ ?_, fun ⟨x⟩ ↦ ?_⟩
  · let φ : P.carrier →ₐ[k] L ⊗[k] H := e.inv.comorphism.toAlgHom
    exact ⟨{ toRingHom := ((cofreeCounit k H L).comp φ).toRingHom
             commutes' := fun l ↦
              (congrArg (cofreeCounit k H L) (e.inv.comorphism.map_algebraMap l)).trans
                (cofreeCounit_algebraMap l) }⟩
  · -- The section `x` trivializes the torsor by the orbit maps `g ↦ x · g`.
    let φ := cofreeLift H (x.restrictScalars k)
    have hφ (l : L) : φ (algebraMap L P.carrier l) = algebraMap L (L ⊗[k] H) l := by
      rw [ComoduleAlgebra.cofreeLift_apply, P.isTorsor.coact_algebraMap]
      simp [Algebra.TensorProduct.algebraMap_apply]
    let φL : P.carrier →ₐ[L] L ⊗[k] H := { toRingHom := φ.toRingHom, commutes' := hφ }
    have hbij : Function.Bijective φL :=
      (ComoduleAlgebra.isTorsor_cofree k H L).bijective_of_coact_eq
        P.isTorsor.bijective_galoisMap φL (ComoduleAlgebra.coact_cofreeLift (x.restrictScalars k))
    let e := AlgEquiv.ofBijective φL hbij
    -- `e` is `φ`, bundled as an equivalence over `L`.
    have he (a : P.carrier) : e.symm (φ a) = a := e.symm_apply_apply a
    -- In this trivialization, the Frobenius is `bσ` for the following element `b`.
    let y : L ⊗[k] H →ₐ[k] L :=
      ((x.restrictScalars k).comp P.frob).comp (e.symm.toAlgHom.restrictScalars k)
    have hy (z : L ⊗[k] H) : y z = x (P.frob (e.symm z)) := by
      simp only [y, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply]
    have hleft : y.comp Algebra.TensorProduct.includeLeft = σ := AlgHom.ext fun l ↦ by
      rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, hy,
        ← Algebra.algebraMap_self_apply l, ← Algebra.TensorProduct.algebraMap_apply,
        e.symm.commutes, P.frob_algebraMap, x.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply]
    obtain ⟨b, hb⟩ : ∃ b : WithConv (H →ₐ[k] L), y = productMap σ (b⁻¹).ofConv := by
      refine ⟨(toConv (y.comp Algebra.TensorProduct.includeRight))⁻¹, ?_⟩
      rw [inv_inv, ofConv_toConv, ← hleft, AlgHom.productMap_comp_includeLeft_includeRight]
    have hfrob : φ.comp P.frob = (cofreeLift H (productMap σ (b⁻¹).ofConv)).comp φ := by
      rw [← hb, ComoduleAlgebra.cofreeLift_comp _ _ P.coact_frob,
        ComoduleAlgebra.cofreeLift_comp _ _ (ComoduleAlgebra.coact_cofreeLift _)]
      refine congrArg _ (AlgHom.ext fun a ↦ ?_)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hy, he]
    let f : ofPoint σ b ⟶ P :=
      ⟨{ toAlgHom := φ
         map_algebraMap := hφ
         coact_map := ComoduleAlgebra.coact_cofreeLift _
         map_frob := DFunLike.congr_fun hfrob }⟩
    exact ⟨b, ⟨(asIso f).symm⟩⟩

end TauCeti.FrobeniusTorsor
