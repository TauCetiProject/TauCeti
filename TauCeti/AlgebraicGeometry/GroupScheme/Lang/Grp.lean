/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Comma.Over

/-!
# Lang's theorem for group schemes over a finite field

Let `k` be a finite field with `q` elements, `G` a group scheme over `k`, not necessarily
commutative, `F` its `q`-power Frobenius and `ψ` an endomorphism of `G`. The *Lang map*
`g ↦ g⁻¹ · ψ (F g)` is a morphism of schemes, in general not a homomorphism.

Frobenius factors through square-zero thickenings, so for every point `c` of the base change of
`G` the map `g ↦ g⁻¹ · c · ψ (F g)` is formally étale. If `G` is locally of finite presentation,
these maps are therefore open. Over an algebraically closed field their images are the orbits of
twisted conjugation, so a geometrically connected `G` has only one orbit: the Lang map is
surjective. Neither smoothness, affineness nor quasi-compactness is needed.

## Main results

* `TauCeti.GroupScheme.formallyEtale_inv_mul_comp_qPowerFrobeniusOver`: the Lang map is formally
  étale, and `formallyEtale_inv_mul_mul_pullback_qPowerFrobeniusOver` the same for its twists by
  points of a base change, which is étale when `G` is locally of finite presentation
  (`etale_inv_mul_mul_pullback_qPowerFrobeniusOver`).
* `TauCeti.GroupScheme.surjective_inv_mul_qPowerFrobeniusOver_comp`: **Lang's theorem**.
* `TauCeti.GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq`: Lang's theorem on points with
  values in an algebraically closed field.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 16.1.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : Grp (Over (Spec (CommRingCat.of k))))

/-- For every morphism `s : S ⟶ Spec k`, every point `c` of the base change `G_S` and every
endomorphism `ψ` of `G`, the map `g ↦ g⁻¹ · c · ψ (F g)` of `G_S` is formally étale, without any
finiteness assumption on `G`. -/
theorem formallyEtale_inv_mul_mul_pullback_qPowerFrobeniusOver (ψ : G ⟶ G) {S : Scheme.{u}}
    (s : S ⟶ Spec (CommRingCat.of k))
    (c : 𝟙_ (Over S) ⟶ ((Over.pullback s).obj G.X)) :
    AlgebraicGeometry.FormallyEtale
      ((𝟙 ((Over.pullback s).obj G.X))⁻¹ * (toUnit _ ≫ c) *
        (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)).left := by
  let H := ((Over.pullback s).obj G.X)
  let σ : H ⟶ H := (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  let L : H ⟶ H := (𝟙 H)⁻¹ * (toUnit H ≫ c) * σ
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
  let x : T ⟶ H := Over.homMk g (by
    rw [← Over.w L, reassoc_of% w]
    rfl)
  have hxy : x ≫ L = j ≫ y := Over.OverMorphism.ext w
  let adj := Over.mapPullbackAdj s
  let j' := (Over.map s).map j
  have hB : (p : Γ(Spec B, ⊤)) = 0 :=
    natCast_eq_zero_of_hom ((Over.map s).obj T').hom (natCast_spec_eq_zero (p := p) (.of k))
  have ha0 : 0 < a := by
    by_contra! h
    have ha1 : Nat.card k = 1 := by simpa [Nat.eq_zero_of_le_zero h] using ha
    exact (not_nontrivial_iff_subsingleton.mpr ((Nat.card_eq_one_iff_unique.mp ha1).1))
      inferInstance
  -- Frobenius of the thickening factors through the square-zero closed subscheme.
  obtain ⟨v, hv⟩ := exists_comp_SpecMap_quotient_mk_eq_iterateFrobenius hB I hI ha0
  have hv' : v ≫ j'.left = (qPowerFrobeniusOver k a ha ((Over.map s).obj T')).left := by
    rw [qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated]
    exact hv
  let t : (Over.map s).obj T' ⟶ (Over.map s).obj T := Over.homMk v (by
    rw [← Over.w j', ← Category.assoc, hv', Over.w])
  have ht : t ≫ j' = qPowerFrobeniusOver k a ha ((Over.map s).obj T') :=
    Over.OverMorphism.ext hv'
  have : Mono j' := by
    have : Mono j'.left := inferInstanceAs (Mono i)
    exact Over.mono_of_mono_left j'
  have htj : j' ≫ t = qPowerFrobeniusOver k a ha ((Over.map s).obj T) := by
    apply (cancel_mono j').mp
    rw [Category.assoc, ht, comp_qPowerFrobeniusOver]
  -- So `z ≫ σ` depends only on the restriction of `z`, through `r`.
  let r (z : T ⟶ H) : T' ⟶ H :=
    adj.homEquiv T' G.X (t ≫ (adj.homEquiv T G.X).symm z ≫ ψ.hom.hom)
  have hr (z : T' ⟶ H) : r (j ≫ z) = z ≫ σ := by
    simp only [r, adj.homEquiv_naturality_left_symm]
    rw [Category.assoc, reassoc_of% ht, ← comp_qPowerFrobeniusOver_assoc,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hjr (z : T ⟶ H) : j ≫ r z = z ≫ σ := by
    simp only [r, ← adj.homEquiv_naturality_left]
    rw [reassoc_of% htj, ← comp_qPowerFrobeniusOver_assoc, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  let c' := toUnit T' ≫ c
  have hc : j ≫ c' = toUnit T ≫ c := by
    rw [← Category.assoc, toUnit_unique (j ≫ toUnit T') (toUnit T)]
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

/-- If `G` is locally of finite presentation, the map `g ↦ g⁻¹ · c · ψ (F g)` of a base change of
`G` is étale. -/
theorem etale_inv_mul_mul_pullback_qPowerFrobeniusOver [LocallyOfFinitePresentation G.X.hom]
    (ψ : G ⟶ G) {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of k))
    (c : 𝟙_ (Over S) ⟶ ((Over.pullback s).obj G.X)) :
    Etale ((𝟙 ((Over.pullback s).obj G.X))⁻¹ * (toUnit _ ≫ c) *
      (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)).left := by
  let H := ((Over.pullback s).obj G.X)
  let M : H ⟶ H := (𝟙 H)⁻¹ * (toUnit H ≫ c) *
    (Over.pullback s).map (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  change Etale M.left
  have : LocallyOfFinitePresentation H.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom s))
  have : AlgebraicGeometry.FormallyEtale M.left :=
    formallyEtale_inv_mul_mul_pullback_qPowerFrobeniusOver k a ha G ψ s c
  have : LocallyOfFinitePresentation (M.left ≫ H.hom) := by
    rw [Over.w M]
    infer_instance
  have := locallyOfFinitePresentation_of_comp M.left H.hom
  exact TauCeti.AlgebraicGeometry.etale_of_formallyEtale M.left

/-- Base change commutes with the formation of `g ↦ g⁻¹ · σ g`. -/
private theorem pullback_map_inv_mul {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of k))
    (φ : G.X ⟶ G.X) :
    (Over.pullback s).map ((𝟙 G.X)⁻¹ * φ) =
      (𝟙 ((Over.pullback s).obj G.X))⁻¹ * (Over.pullback s).map φ := by
  rw [eq_inv_mul_iff_mul_eq]
  change 𝟙 ((Over.pullback s).obj G.X) * _ = _
  rw [← (Over.pullback s).map_id, ← (Over.pullback s).map_mul, mul_inv_cancel_left]

/-- The Lang map `g ↦ g⁻¹ · ψ (F g)` of a group scheme over a finite field is formally étale, for
every endomorphism `ψ` and without any finiteness assumption. -/
theorem formallyEtale_inv_mul_comp_qPowerFrobeniusOver (ψ : G ⟶ G) :
    AlgebraicGeometry.FormallyEtale
      ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)).left := by
  let s := 𝟙 (Spec (CommRingCat.of k))
  let L : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  have : AlgebraicGeometry.FormallyEtale ((Over.pullback s).map L).left := by
    have h := formallyEtale_inv_mul_mul_pullback_qPowerFrobeniusOver k a ha G ψ s 1
    rw [MonObj.comp_one, _root_.mul_one, ← pullback_map_inv_mul] at h
    exact h
  have : AlgebraicGeometry.FormallyEtale (pullback.fst G.X.hom s ≫ L.left) := by
    rw [← (Over.isPullback_pullback_map_left s L).w]
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.FormallyEtale)
    (pullback.fst G.X.hom s) L.left).1 this

/-- The base change of the Lang map to an algebraically closed field is surjective. -/
private theorem surjective_pullback_map_inv_mul_qPowerFrobeniusOver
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
  let σ : H ⟶ H := (Over.pullback s).map φ
  have : IsMonHom σ := inferInstanceAs (IsMonHom ((Over.pullback s).map φ))
  have : LocallyOfFinitePresentation H.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom s))
  have : ConnectedSpace H.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := G.X.hom) s _ _
      (IsPullback.of_hasPullback G.X.hom s)
  -- Each orbit map `g ↦ g⁻¹ · c · σ g` is étale, hence open.
  have hopen (c : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) :
      IsOpen (Set.range ((𝟙 H)⁻¹ * (toUnit H ≫ c) * σ).left) := by
    let M : H ⟶ H := (𝟙 H)⁻¹ * (toUnit H ≫ c) * σ
    have : Etale M.left := etale_inv_mul_mul_pullback_qPowerFrobeniusOver k a ha G ψ s c
    exact M.left.isOpenMap.isOpen_range
  change Surjective ((Over.pullback s).map ((𝟙 G.X)⁻¹ * φ)).left
  rw [pullback_map_inv_mul]
  exact surjective_inv_mul_of_isOpen_range (𝟙 H) σ hopen

/-- **Lang's theorem.** The Lang map `g ↦ g⁻¹ · ψ (F g)` of a geometrically connected group scheme
`G` locally of finite presentation over a finite field is surjective, for every endomorphism `ψ`
of `G`. -/
theorem surjective_inv_mul_qPowerFrobeniusOver_comp [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) :
    Surjective ((𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)).left := by
  let K := AlgebraicClosure k
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let L : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  have : Surjective ((Over.pullback s).map L).left :=
    surjective_pullback_map_inv_mul_qPowerFrobeniusOver k a ha G ψ K
  -- Surjectivity descends along the surjective base change `G_K ⟶ G`.
  have : Surjective s := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (((Over.pullback s).map L).left ≫ pullback.fst G.X.hom s) := inferInstance
  rw [(Over.isPullback_pullback_map_left s L).w] at this
  exact Surjective.of_comp (pullback.fst G.X.hom s) L.left

/-- **Lang's theorem** on geometric points. Let `G` be a geometrically connected group scheme
locally of finite presentation over a finite field `k`, let `ψ` be an endomorphism of `G` and `K`
an algebraically closed extension of `k`. Every `K`-point `y` of `G` is `x⁻¹ · ψ (F x)` for a
`K`-point `x`. -/
theorem exists_inv_mul_qPowerFrobeniusOver_comp_eq [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra k K]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X,
      x⁻¹ * (qPowerFrobeniusOver k a ha _ ≫ x ≫ ψ.hom.hom) = y := by
  let L : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * (qPowerFrobeniusOver k a ha G.X ≫ ψ.hom.hom)
  have := surjective_inv_mul_qPowerFrobeniusOver_comp k a ha G ψ
  have : Surjective L.left := this
  have : LocallyOfFiniteType (L.left ≫ G.X.hom) := by
    rw [Over.w L]
    infer_instance
  have := locallyOfFiniteType_of_comp L.left G.X.hom
  obtain ⟨x₀, hx₀⟩ := (L.left.exists_comp_eq_iff_mem_range y.left).2 (L.left.surjective _)
  let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ G.X := Over.homMk x₀ (by
    rw [← Over.w L, reassoc_of% hx₀, Over.w y])
  have hx : x ≫ L = y := Over.OverMorphism.ext hx₀
  refine ⟨x, ?_⟩
  simpa only [L, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    comp_qPowerFrobeniusOver_assoc] using hx

end TauCeti.GroupScheme
