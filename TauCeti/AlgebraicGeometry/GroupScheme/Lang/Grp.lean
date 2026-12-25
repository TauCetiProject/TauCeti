/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Lang's theorem for group schemes over a finite field

Let `k` be a finite field with `q` elements, `G` a group scheme over `k`, not necessarily
commutative, `F` its `q`-power Frobenius and `ψ` an endomorphism of `G`. The *Lang map*
`g ↦ g⁻¹ · ψ (F g)` is a morphism of schemes, in general not a homomorphism.

The Frobenius of a square-zero thickening factors through the closed subscheme it thickens, so for
every point `c` of the base change of `G` the map `g ↦ g⁻¹ · c · ψ (F g)` is formally étale; here
`ψ` can be any endomorphism of the scheme `G`. If `G` is locally of finite presentation, these maps
are étale, hence open. Over an algebraically closed field their images are the orbits of twisted
conjugation, so a geometrically connected `G` has only one orbit: the Lang map is surjective.
Neither smoothness, affineness nor quasi-compactness is needed.

## Main results

* `TauCeti.GroupScheme.formallyEtale_inv_mul_qPowerFrobeniusOver_comp`: the Lang map is formally
  étale, and étale when `G` is locally of finite presentation
  (`TauCeti.GroupScheme.etale_inv_mul_qPowerFrobeniusOver_comp`).
* `TauCeti.GroupScheme.formallyEtale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp` and
  `TauCeti.GroupScheme.etale_inv_mul_mul_pullback_map_qPowerFrobeniusOver_comp`: the same for the
  twists of the Lang map by points of a base change of `G`.
* `TauCeti.GroupScheme.surjective_inv_mul_qPowerFrobeniusOver_comp`: **Lang's theorem**.
* `TauCeti.GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq`: Lang's theorem on points with
  values in a separably closed field.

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

include ha in
omit [Fact p.Prime] [CharP k p] in
/-- The exponent of the order of a finite field is positive. -/
private theorem pos_of_natCard_eq_pow : 0 < a := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have h1 : Nat.card k = 1 := by rw [ha, h, pow_zero]
  exact not_subsingleton k (Nat.card_eq_one_iff_unique.1 h1).1

/-- Let `j : T ⟶ T'` be the inclusion of the closed subscheme of an affine `S`-scheme defined by an
ideal of square zero, and let `σ` be the base change to `S` of the composite of the Frobenius of `X`
with `φ : X ⟶ Y`. For a `T'`-point `z`, the point `z ≫ σ` depends only on the restriction of `z` to
`T`, through a map `r` from `T`-points to `T'`-points. -/
private theorem exists_comp_pullback_map_qPowerFrobeniusOver_comp_eq
    {X Y : Over (Spec (CommRingCat.of k))} (φ : X ⟶ Y) {S : Scheme.{u}}
    (s : S ⟶ Spec (CommRingCat.of k)) {B : CommRingCat.{u}} (I : Ideal B) (hI : I ^ 2 = ⊥)
    (h : Spec B ⟶ S) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let j : Over.mk (i ≫ h) ⟶ Over.mk h := Over.homMk i
    let σ := (Over.pullback s).map (qPowerFrobeniusOver k a ha X ≫ φ)
    ∃ r : (Over.mk (i ≫ h) ⟶ (Over.pullback s).obj X) → (Over.mk h ⟶ (Over.pullback s).obj Y),
      (∀ z, r (j ≫ z) = z ≫ σ) ∧ ∀ z, j ≫ r z = z ≫ σ := by
  intro i j σ
  let adj := Over.mapPullbackAdj s
  let j' := (Over.map s).map j
  have hB : (p : Γ(Spec B, ⊤)) = 0 :=
    natCast_eq_zero_of_hom ((Over.map s).obj (Over.mk h)).hom
      (natCast_spec_eq_zero (p := p) (.of k))
  obtain ⟨v, hv⟩ := exists_comp_SpecMap_quotient_mk_eq_iterateFrobenius hB I hI
    (pos_of_natCard_eq_pow k a ha)
  have hv' : v ≫ j'.left = (qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk h))).left := by
    rw [qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated]
    exact hv
  let t : (Over.map s).obj (Over.mk h) ⟶ (Over.map s).obj (Over.mk (i ≫ h)) := Over.homMk v (by
    rw [← Over.w j', ← Category.assoc, hv', Over.w])
  have ht : t ≫ j' = qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk h)) :=
    Over.OverMorphism.ext hv'
  have : Mono j' := by
    have : Mono j'.left := inferInstanceAs (Mono i)
    exact Over.mono_of_mono_left j'
  have htj : j' ≫ t = qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk (i ≫ h))) := by
    apply (cancel_mono j').mp
    rw [Category.assoc, ht, comp_qPowerFrobeniusOver]
  refine ⟨fun z ↦ adj.homEquiv _ Y (t ≫ (adj.homEquiv _ X).symm z ≫ φ), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [adj.homEquiv_naturality_left_symm]
    rw [Category.assoc, reassoc_of% ht, ← comp_qPowerFrobeniusOver_assoc,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  · simp only [← adj.homEquiv_naturality_left]
    rw [reassoc_of% htj, ← comp_qPowerFrobeniusOver_assoc, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]

/-- A morphism of schemes locally of finite presentation over `S` is étale if it is formally
étale. -/
private theorem etale_left_of_formallyEtale {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [LocallyOfFinitePresentation X.hom] [LocallyOfFinitePresentation Y.hom]
    [AlgebraicGeometry.FormallyEtale f.left] : Etale f.left := by
  have : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by
    rw [Over.w f]
    infer_instance
  have := locallyOfFinitePresentation_of_comp f.left Y.hom
  exact TauCeti.AlgebraicGeometry.etale_of_formallyEtale f.left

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
    simp only [L, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc,
      toUnit_unique (z ≫ toUnit H) (toUnit T)]
  rw [AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient]
  intro B I hI g h w
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let T' := Over.mk (h ≫ H.hom)
  let T := Over.mk (i ≫ h ≫ H.hom)
  let j : T ⟶ T' := Over.homMk i
  let y : T' ⟶ H := Over.homMk h
  -- In the two uses of `rfl` below, the structure morphism of `T` or `T'` is unfolded.
  let x : T ⟶ H := Over.homMk g (by
    rw [← Over.w L, reassoc_of% w]
    rfl)
  have hxy : x ≫ L = j ≫ y := Over.OverMorphism.ext w
  obtain ⟨r, hr, hjr⟩ : ∃ r : (T ⟶ H) → (T' ⟶ H),
      (∀ z, r (j ≫ z) = z ≫ σ) ∧ ∀ z, j ≫ r z = z ≫ σ :=
    exists_comp_pullback_map_qPowerFrobeniusOver_comp_eq k a ha φ s I hI (h ≫ H.hom)
  let c' := toUnit T' ≫ c
  have hc : j ≫ c' = toUnit T ≫ c := by
    rw [← Category.assoc, toUnit_unique (j ≫ toUnit T') (toUnit T)]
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
    let z : T' ⟶ H := Over.homMk l (by rw [← Over.w L, reassoc_of% hl']; rfl)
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
  exact etale_left_of_formallyEtale _

/-- The map `g ↦ g⁻¹ · φ (F g)` of a group scheme `G` over a finite field is formally étale, for
every endomorphism `φ` of the `k`-scheme `G` and without any finiteness assumption. The Lang map is
the case `φ = 𝟙`. -/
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
  exact etale_left_of_formallyEtale _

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
of `G`. -/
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
locally of finite presentation over a finite field `k`, let `ψ` be an endomorphism of `G` and `K`
a separably closed extension of `k`. Every `K`-point `y` of `G` is `x⁻¹ · ψ (F x)` for a
`K`-point `x`. -/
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
  let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X := Over.homMk x₀ (by
    rw [← Over.w L, reassoc_of% hx₀, Over.w y])
  have hx : x ≫ L = y := Over.OverMorphism.ext hx₀
  refine ⟨x, ?_⟩
  simpa only [L, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    comp_qPowerFrobeniusOver_assoc] using hx

end TauCeti.GroupScheme
