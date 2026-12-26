/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Lang's theorem for group schemes over a finite field

Let `k` be a finite field with `q` elements, `G` a group scheme over `k`, not necessarily
commutative, and `F` its `q`-power Frobenius.

For an endomorphism `φ` of the `k`-scheme `G`, which need not respect the group structure, the map
`g ↦ g⁻¹ · φ (F g)` is formally étale, and so is `g ↦ g⁻¹ · c · φ (F g)` for every point `c` of a
base change of `G`: the Frobenius of a square-zero thickening factors through the closed subscheme
it thickens. If `G` is locally of finite presentation, these maps are étale, hence open.

For an endomorphism `ψ` of the group scheme `G`, the map `g ↦ g⁻¹ · ψ (F g)` is the *Lang map*
of `ψ`. It is a morphism of schemes, in general not a homomorphism. Since `ψ` is a homomorphism, the
images of the maps `g ↦ g⁻¹ · c · ψ (F g)` over an algebraically closed field are the orbits of
twisted conjugation `g • c = g · c · ψ (F g)⁻¹`. If `G` is locally of finite presentation and
geometrically connected, these orbits are open, so there is only one: the Lang map is surjective.
Neither smoothness, affineness nor quasi-compactness is needed.

## Main results

* `TauCeti.GroupScheme.formallyEtale_inv_mul_qPowerFrobeniusOver_comp`: the map
  `g ↦ g⁻¹ · φ (F g)` is formally étale for every endomorphism `φ` of the `k`-scheme `G`, and étale
  when `G` is locally of finite presentation
  (`TauCeti.GroupScheme.etale_inv_mul_qPowerFrobeniusOver_comp`).
* `TauCeti.GroupScheme.formallyEtale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp` and
  `TauCeti.GroupScheme.etale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp`: the same for
  `g ↦ g⁻¹ · c · φ (F g)`, for the points `c` of a base change of `G`.
* `TauCeti.GroupScheme.surjective_inv_mul_qPowerFrobeniusOver_comp`: **Lang's theorem**, the Lang
  map of an endomorphism of the group scheme `G` is surjective if `G` is locally of finite
  presentation and geometrically connected.
* `TauCeti.GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq` and
  `TauCeti.GroupScheme.surjective_commutatorMap_qPowerFrobeniusOver_comp`: Lang's theorem on points
  with values in a separably closed field, for `x ↦ x⁻¹ · ψ (F x)` and for `x ↦ x · ψ (F x)⁻¹`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 17.96.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a)

variable (G : Grp (Over (Spec (CommRingCat.of k))))

/-- For every morphism `s : S ⟶ Spec k`, every point `c` of the base change `G_S` and every
endomorphism `φ` of the `k`-scheme `G`, the map `g ↦ g⁻¹ · c · φ (F g)` of `G_S` is formally étale,
without any finiteness assumption on `G`. -/
theorem formallyEtale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp (φ : G.X ⟶ G.X)
    {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of k))
    (c : 𝟙_ (Over S) ⟶ ((Over.pullback s).obj G.X)) :
    AlgebraicGeometry.FormallyEtale
      ((𝟙 ((Over.pullback s).obj G.X))⁻¹ * (toUnit _ ≫ c) *
        (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ φ)).left := by
  let H := ((Over.pullback s).obj G.X)
  let σ : H ⟶ H := (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ φ)
  let L : H ⟶ H := (𝟙 H)⁻¹ * (toUnit H ≫ c) * σ
  -- Only abbreviate the map by `L`, so that the formula `hL` on points applies to it.
  change AlgebraicGeometry.FormallyEtale L.left
  have hL {T : Over S} (z : T ⟶ H) : z ≫ L = z⁻¹ * (toUnit T ≫ c) * (z ≫ σ) := by
    simp only [L, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, comp_toUnit_assoc]
  rw [AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient]
  intro B I hI g h w
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let T' := Over.mk (h ≫ H.hom)
  let T := Over.mk (i ≫ h ≫ H.hom)
  let j : T ⟶ T' := Over.homMk i
  let y : T' ⟶ H := Over.homMk h
  let x : T ⟶ H := Over.homMk g (L.comp_hom_eq_of_comm w)
  have hxy : x ≫ L = j ≫ y := Over.OverMorphism.ext w
  obtain ⟨r, hr, hjr⟩ : ∃ r : (T ⟶ H) → (T' ⟶ H),
      (∀ z, r (j ≫ z) = z ≫ σ) ∧ ∀ z, j ≫ r z = z ≫ σ :=
    exists_comp_pullback_map_qPowerFrobeniusOver_comp_eq k a ha φ s I hI (h ≫ H.hom)
  let c' := toUnit T' ≫ c
  have hc : j ≫ c' = toUnit T ≫ c := comp_toUnit_assoc j c
  -- The unique lift of `x` over `y` is `c' * r x * y⁻¹`.
  have hlift : j ≫ (c' * r x * y⁻¹) = x := by
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hc, hjr, ← hxy, hL]
    group
  have hLift (z : T' ⟶ H) (hz : j ≫ z = x) : z ≫ L = z⁻¹ * c' * r x := by
    rw [hL, ← hr, hz]
  refine ⟨(c' * r x * y⁻¹).left, ⟨congrArg (fun z ↦ z.left) hlift, ?_⟩, ?_⟩
  · have he : (c' * r x * y⁻¹) ≫ L = y := by
      rw [hLift _ hlift]
      group
    exact congrArg (fun z ↦ z.left) he
  · intro l ⟨hl, hl'⟩
    let z : T' ⟶ H := Over.homMk l (L.comp_hom_eq_of_comp_left_eq hl')
    have hz : j ≫ z = x := Over.OverMorphism.ext hl
    have hzy : z ≫ L = y := Over.OverMorphism.ext hl'
    have he : z = c' * r x * y⁻¹ := by
      rw [← hzy, hLift z hz]
      group
    exact congrArg (fun z ↦ z.left) he

/-- If `G` is locally of finite presentation, the map `g ↦ g⁻¹ · c · φ (F g)` of a base change of
`G` is étale, for every endomorphism `φ` of the `k`-scheme `G`. -/
theorem etale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp
    [LocallyOfFinitePresentation G.X.hom] (φ : G.X ⟶ G.X) {S : Scheme.{u}}
    (s : S ⟶ Spec (CommRingCat.of k)) (c : 𝟙_ (Over S) ⟶ ((Over.pullback s).obj G.X)) :
    Etale ((𝟙 ((Over.pullback s).obj G.X))⁻¹ * (toUnit _ ≫ c) *
      (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ φ)).left := by
  have := formallyEtale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp k a ha G φ s c
  exact TauCeti.AlgebraicGeometry.etale_left_of_formallyEtale _

/-- The map `g ↦ g⁻¹ · φ (F g)` of a group scheme `G` over a finite field is formally étale, for
every endomorphism `φ` of the `k`-scheme `G` and without any finiteness assumption. If `φ` is a
homomorphism of group schemes, this map is the Lang map of `φ`. -/
theorem formallyEtale_inv_mul_qPowerFrobeniusOver_comp (φ : G.X ⟶ G.X) :
    AlgebraicGeometry.FormallyEtale ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ φ)).left := by
  let s := 𝟙 (Spec (CommRingCat.of k))
  let L : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ φ)
  have : AlgebraicGeometry.FormallyEtale ((Over.pullback s).map L).left := by
    have h := formallyEtale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp k a ha G φ s 1
    rw [MonObj.comp_one, _root_.mul_one] at h
    rwa [Functor.map_mul, Functor.map_inv', CategoryTheory.Functor.map_id]
  have : AlgebraicGeometry.FormallyEtale (pullback.fst G.X.hom s ≫ L.left) := by
    rw [← (Over.isPullback_pullback_map_left s L).w]
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.FormallyEtale)
    (pullback.fst G.X.hom s) L.left).1 this

/-- The map `g ↦ g⁻¹ · φ (F g)` of a group scheme `G` locally of finite presentation over a finite
field is étale, for every endomorphism `φ` of the `k`-scheme `G`. -/
theorem etale_inv_mul_qPowerFrobeniusOver_comp [LocallyOfFinitePresentation G.X.hom]
    (φ : G.X ⟶ G.X) : Etale ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ φ)).left := by
  have := formallyEtale_inv_mul_qPowerFrobeniusOver_comp k a ha G φ
  exact TauCeti.AlgebraicGeometry.etale_left_of_formallyEtale _

/-- The base change of the Lang map to an algebraically closed field is surjective. -/
private theorem surjective_pullback_map_inv_mul_qPowerFrobeniusOver_comp
    [LocallyOfFinitePresentation G.X.hom] [GeometricallyConnected G.X.hom] (ψ : G ⟶ G)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    Surjective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map
      ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom))).left := by
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let H := ((Over.pullback s).obj G.X)
  let φ := qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom
  have : IsMonHom φ := by
    have hφ : φ = (qPowerFrobeniusGrpHom k a ha G ≫ ψ).hom.hom := by
      simp [φ, qPowerFrobeniusGrpHom_hom_hom]
    rw [hφ]
    infer_instance
  have : ConnectedSpace H.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := G.X.hom) s _ _
      (IsPullback.of_hasPullback G.X.hom s)
  rw [Functor.map_mul, Functor.map_inv', CategoryTheory.Functor.map_id]
  -- Each orbit map `g ↦ g⁻¹ · c · ψ (F g)` is étale, hence open.
  refine surjective_inv_mul_of_isOpen_range (𝟙 H) ((Over.pullback s).map φ) fun c ↦ ?_
  have := etale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp k a ha G ψ.hom.hom s c
  exact (Scheme.Hom.isOpenMap _).isOpen_range

/-- **Lang's theorem.** The Lang map `g ↦ g⁻¹ · ψ (F g)` of a geometrically connected group scheme
`G` locally of finite presentation over a finite field is surjective, for every endomorphism `ψ`
of the group scheme `G`. -/
theorem surjective_inv_mul_qPowerFrobeniusOver_comp [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) :
    Surjective ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)).left := by
  let K := AlgebraicClosure k
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  -- Surjectivity descends along the faithfully flat base change `G_K ⟶ G`.
  exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact (P := @Surjective)
    (Over.isPullback_pullback_map_left s _)
    (surjective_pullback_map_inv_mul_qPowerFrobeniusOver_comp k a ha G ψ K)

/-- **Lang's theorem** on geometric points. Let `G` be a geometrically connected group scheme
locally of finite presentation over a finite field `k`, let `ψ` be an endomorphism of the group
scheme `G` and `K` a separably closed extension of `k`. Every `K`-point `y` of `G` is
`x⁻¹ · ψ (F x)` for a `K`-point `x`. -/
theorem exists_inv_mul_qPowerFrobeniusOver_comp_eq [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) (K : Type u) [Field K] [IsSepClosed K]
    [Algebra k K]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X,
      x⁻¹ * (qPowerFrobeniusOver k a ha _ ≫ x ≫ ψ.hom.hom) = y := by
  let L : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  have : Surjective L.left := surjective_inv_mul_qPowerFrobeniusOver_comp k a ha G ψ
  have : Etale L.left := etale_inv_mul_qPowerFrobeniusOver_comp k a ha G ψ.hom.hom
  let y₀ : Spec (CommRingCat.of K) ⟶ G.X.left := y.left
  obtain ⟨g, hg⟩ := L.left.surjective (y₀ default)
  obtain ⟨x₀, hx₀, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed L.left y₀ g hg
  let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X :=
    Over.homMk x₀ ((L.comp_hom_eq_of_comp_left_eq hx₀).trans (Over.w y))
  have hx : x ≫ L = y := Over.OverMorphism.ext hx₀
  refine ⟨x, ?_⟩
  simpa only [L, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    comp_qPowerFrobeniusOver_assoc] using hx

/-- **Lang's theorem** on geometric points, for the map `x ↦ x · ψ (F x)⁻¹`. Let `G` be a
geometrically connected group scheme locally of finite presentation over a finite field `k`, let `ψ`
be an endomorphism of the group scheme `G` and `K` a separably closed extension of `k`. Then
`x ↦ x · ψ (F x)⁻¹`, the `MonoidHom.commutatorMap` of `x ↦ ψ (F x)`, is surjective on the `K`-points
of `G`. -/
theorem surjective_commutatorMap_qPowerFrobeniusOver_comp [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) (K : Type u) [Field K] [IsSepClosed K]
    [Algebra k K] :
    Function.Surjective (MonoidHom.commutatorMap
      fun x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X ↦
        qPowerFrobeniusOver k a ha _ ≫ x ≫ ψ.hom.hom) := by
  intro y
  obtain ⟨x, hx⟩ := exists_inv_mul_qPowerFrobeniusOver_comp_eq k a ha G ψ K y
  refine ⟨x⁻¹, ?_⟩
  rw [MonoidHom.commutatorMap_apply, GrpObj.inv_comp, GrpObj.comp_inv, div_inv_eq_mul, hx]

end TauCeti.GroupScheme
