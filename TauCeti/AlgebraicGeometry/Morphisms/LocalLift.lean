/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.RingHom.Pure

/-!
# Flatness, reducedness and generalizations from lifts of the local schemes

Let `x` be a point of a scheme `X`. If the canonical morphism `Spec 𝒪_{X, x} ⟶ X` lifts along a
morphism `p : T ⟶ X`, then the lift sends the closed point to a point `t` over `x`, and the map
`𝒪_{X, x} → 𝒪_{T, t}` has a retraction. It is therefore pure and injective, so flatness and
reducedness pass from `T` to `X` at `x`.

This applies when the points of `X` with values in local rings are easier to describe than an
open cover: it is enough that every such point factors through one of a family of morphisms
`p : T ⟶ X` from schemes that are flat, or reduced. The morphisms `p` need not be open immersions
or flat, and they need not be of finite presentation.

Similarly, a morphism `f : X ⟶ Y` is generalizing if the points of `X` with values in fields lift to
domains: for every point `x`, every prime `𝔮` of `𝒪_{Y, f x}` should be the kernel of a map to a
domain `R` over which `Spec κ(x) ⟶ X` lifts to a morphism `Spec R ⟶ X`. The image of the generic
point of `Spec R` is then a generalization of `x` over the point of `Y` given by `𝔮`. All base
changes of `f` are generalizing if this holds for every point of `X` with values in a field `k` and
every local ring `A` over `Y` that maps to `k`, in place of `κ(x)` and `𝒪_{Y, f x}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_stalkMap_comp_eq_id`: a lift of `Spec 𝒪_{X, x} ⟶ X` along `p`
  gives a point `t` over `x` and a retraction of the map of stalks at `t`.
* `AlgebraicGeometry.Scheme.Hom.flat_specMap_fromSpecStalk_comp`: for a map `𝒪_{X, x} → R` which is
  flat over `𝒪_{Y, f x}`, the morphism `Spec R ⟶ X ⟶ Y` is flat.
* `AlgebraicGeometry.Flat.of_forall_exists_fromSpecStalk_lift`: a morphism `f : X ⟶ Y` is flat if
  each `Spec 𝒪_{X, x} ⟶ X` lifts along some `p` with `p ≫ f` flat.
* `AlgebraicGeometry.isReduced_of_forall_exists_fromSpecStalk_lift`: a scheme `X` is reduced if
  each `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` with `T` reduced.
* `AlgebraicGeometry.Scheme.Hom.generalizingMap_of_forall_exists_lift`: a morphism `f : X ⟶ Y` is
  generalizing if each `Spec κ(x) ⟶ X` lifts to domains over `𝒪_{Y, f x}` with arbitrary kernel.
* `AlgebraicGeometry.Scheme.Hom.universally_generalizingMap_of_forall_exists_lift`: every base
  change of `f : X ⟶ Y` is generalizing if each `Spec k ⟶ X`, for `k` a field, lifts to domains over
  the local rings `A` over `Y` that map to `k`, with arbitrary kernel below that of `A → k`.
* `AlgebraicGeometry.Scheme.Hom.universally_generalizingMap_of_forall_exists_algHom_lift`: the same
  criterion for a scheme over `Spec O`, in terms of algebras over `O`.
-/

public section

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

variable {T X Y : Scheme.{u}}

/-- If `Spec 𝒪_{X, x} ⟶ X` lifts along `p : T ⟶ X`, then the map of stalks of `p` at some point
over `x` has a retraction. -/
theorem Scheme.Hom.exists_stalkMap_comp_eq_id (p : T ⟶ X) {x : X}
    (s : Spec (X.presheaf.stalk x) ⟶ T) (hs : s ≫ p = X.fromSpecStalk x) :
    ∃ t : T, p t = x ∧ ∃ ρ : T.presheaf.stalk t ⟶ X.presheaf.stalk (p t),
      p.stalkMap t ≫ ρ = 𝟙 _ := by
  obtain ⟨c, hc⟩ : ∃ c : ↥(Spec (X.presheaf.stalk x)), X.fromSpecStalk x c = x :=
    ⟨closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
  have hinv {g : Spec (X.presheaf.stalk x) ⟶ X} (hg : g = X.fromSpecStalk x) :
      ∃ ρ, g.stalkMap c ≫ ρ = 𝟙 _ := by
    subst hg
    have := Scheme.isIso_stalkMap_fromSpecStalk X x c
    exact ⟨inv _, IsIso.hom_inv_id _⟩
  obtain ⟨ρ, hρ⟩ := hinv hs
  rw [Scheme.Hom.stalkMap_comp] at hρ
  exact ⟨s c, congr($hs c).trans hc, s.stalkMap c ≫ ρ, (Category.assoc _ _ _).symm.trans hρ⟩

/-- If the composition of `𝒪_{Y, f x} → 𝒪_{X, x}` with a map `𝒪_{X, x} → R` is flat, then the
morphism `Spec R ⟶ Spec 𝒪_{X, x} ⟶ X ⟶ Y` is flat. -/
theorem Scheme.Hom.flat_specMap_fromSpecStalk_comp (f : X ⟶ Y) {x : X} {R : Type u} [CommRing R]
    (φ : X.presheaf.stalk x →+* R) (h : (φ.comp (f.stalkMap x).hom).Flat) :
    Flat (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x ≫ f) := by
  have : Flat (Spec.map (f.stalkMap x ≫ CommRingCat.ofHom φ)) := Flat.SpecMap_iff.2 h
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc]
  infer_instance

/-- **Flatness from local lifts.** A morphism `f : X ⟶ Y` is flat if, for every point `x` of `X`,
the morphism `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` such that `p ≫ f` is flat. -/
theorem Flat.of_forall_exists_fromSpecStalk_lift (f : X ⟶ Y)
    (H : ∀ x : X, ∃ (T : Scheme.{u}) (p : T ⟶ X) (s : Spec (X.presheaf.stalk x) ⟶ T),
      s ≫ p = X.fromSpecStalk x ∧ Flat (p ≫ f)) : Flat f := by
  refine Flat.of_stalkMap f fun x ↦ ?_
  obtain ⟨T, p, s, hs, hflat⟩ := H x
  obtain ⟨t, rfl, ρ, hρ⟩ := p.exists_stalkMap_comp_eq_id s hs
  have h := Flat.stalkMap (p ≫ f) t
  rw [Scheme.Hom.stalkMap_comp] at h
  refine h.of_comp_of_isPure (.of_comp (g := ρ.hom) ?_)
  have hρ' : ρ.hom.comp (p.stalkMap t).hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, hρ, CommRingCat.hom_id]
  exact hρ' ▸ RingHom.IsPure.id _

/-- **Reducedness from local lifts.** A scheme `X` is reduced if, for every point `x` of `X`, the
morphism `Spec 𝒪_{X, x} ⟶ X` lifts along some `p : T ⟶ X` with `T` reduced. -/
theorem isReduced_of_forall_exists_fromSpecStalk_lift
    (H : ∀ x : X, ∃ (T : Scheme.{u}) (p : T ⟶ X) (s : Spec (X.presheaf.stalk x) ⟶ T),
      s ≫ p = X.fromSpecStalk x ∧ IsReduced T) : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨T, p, s, hs, hred⟩ := H x
    obtain ⟨t, rfl, ρ, hρ⟩ := p.exists_stalkMap_comp_eq_id s hs
    refine isReduced_of_injective (p.stalkMap t).hom
      (Function.LeftInverse.injective (g := ρ.hom) fun a ↦ ?_)
    rw [← CommRingCat.comp_apply, hρ, CommRingCat.id_apply]
  exact isReduced_of_isReduced_stalk X

/-- **Generalizing morphisms from lifts to domains.** A morphism `f : X ⟶ Y` is generalizing if for
every point `x` of `X` and every prime `𝔮` of `𝒪_{Y, f x}` there are a domain `R` over `𝒪_{Y, f x}`,
in which the kernel of `𝒪_{Y, f x} → R` is `𝔮`, a map `R → κ(x)`, and a morphism `Spec R ⟶ X` over
`Y` that restricts to `Spec κ(x) ⟶ X`. -/
theorem Scheme.Hom.generalizingMap_of_forall_exists_lift (f : X ⟶ Y)
    (H : ∀ (x : X) (𝔮 : Ideal (Y.presheaf.stalk (f x))) [𝔮.IsPrime],
      ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (φ : Y.presheaf.stalk (f x) ⟶ R)
        (ψ : R ⟶ X.residueField x) (p : Spec R ⟶ X), RingHom.ker φ.hom = 𝔮 ∧
        Spec.map ψ ≫ p = X.fromSpecResidueField x ∧
        p ≫ f = Spec.map φ ≫ Y.fromSpecStalk (f x)) : GeneralizingMap f := by
  intro x y hy
  obtain ⟨𝔮, rfl⟩ : y ∈ Set.range (Y.fromSpecStalk (f x)) := by
    rw [Scheme.range_fromSpecStalk]
    exact hy
  have := 𝔮.isPrime
  obtain ⟨R, _, φ, ψ, p, hφ, hψ, hp⟩ := H x 𝔮.asIdeal
  let s : Spec (X.residueField x) := default
  have hx : p (Spec.map ψ s) = x := by
    rw [← Scheme.Hom.comp_apply, hψ, Scheme.fromSpecResidueField_apply]
  let η : Spec R := (⊥ : PrimeSpectrum R)
  have h : η ⤳ Spec.map ψ s := (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  have hη : Spec.map φ η = 𝔮 := PrimeSpectrum.ext <| by
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot,
      ← RingHom.ker_eq_comap_bot, hφ]
  refine ⟨p η, (h.map p.continuous).trans (specializes_of_eq hx), ?_⟩
  rw [← Scheme.Hom.comp_apply, hp, Scheme.Hom.comp_apply, hη]

/-- **Universally generalizing morphisms from lifts to domains.** All base changes of a morphism
`f : X ⟶ Y` are generalizing if the points of `X` with values in fields lift to domains as follows.
Let `A` be a local ring with a map `κ` to a field `k`, and let `g : Spec k ⟶ X` and `b : Spec A ⟶ Y`
be compatible. Then for every prime `𝔮` of `A` in the kernel of `κ` there are a domain `R` over `A`,
in which the kernel of `A → R` is `𝔮`, a map `R → k` over `A`, and a morphism `Spec R ⟶ X` over `Y`
that restricts to `g`. -/
theorem Scheme.Hom.universally_generalizingMap_of_forall_exists_lift (f : X ⟶ Y)
    (H : ∀ {A : CommRingCat.{u}} [IsLocalRing A] {k : Type u} [Field k] (κ : A ⟶ .of k)
      (g : Spec (.of k) ⟶ X) (b : Spec A ⟶ Y), g ≫ f = Spec.map κ ≫ b →
      ∀ (𝔮 : Ideal A) [𝔮.IsPrime], 𝔮 ≤ RingHom.ker κ.hom →
      ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (φ : A ⟶ R) (ψ : R ⟶ .of k) (p : Spec R ⟶ X),
        RingHom.ker φ.hom = 𝔮 ∧ φ ≫ ψ = κ ∧ Spec.map ψ ≫ p = g ∧ p ≫ f = Spec.map φ ≫ b) :
    (topologically GeneralizingMap).universally f := by
  intro X' Y' i₁ i₂ f' hf
  refine f'.generalizingMap_of_forall_exists_lift fun x 𝔮 _ ↦ ?_
  -- the prime `𝔮` lies in the maximal ideal, which is the kernel of `𝒪_{Y', f' x} → κ(f' x)`
  have h𝔮 : 𝔮 ≤ RingHom.ker (Y'.residue (f' x) ≫ f'.residueFieldMap x).hom := by
    have h1 : RingHom.ker (Y'.residue (f' x)).hom = maximalIdeal _ :=
      ker_eq_maximalIdeal _ (Y'.residue_surjective (f' x))
    rw [CommRingCat.hom_comp, ← RingHom.comap_ker]
    exact (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)).trans
      (h1.ge.trans (Ideal.ker_le_comap _))
  have hx : Spec.map (Y'.residue (f' x) ≫ f'.residueFieldMap x) ≫ Y'.fromSpecStalk (f' x) =
      X'.fromSpecResidueField x ≫ f' := by
    rw [Spec.map_comp, Category.assoc]
    exact f'.SpecMap_residueFieldMap_fromSpecResidueField x
  obtain ⟨R, _, φ, ψ, p, hφ, hψ, hp, hpb⟩ := H (k := X'.residueField x) _
    (X'.fromSpecResidueField x ≫ i₁) (Y'.fromSpecStalk (f' x) ≫ i₂)
    (by rw [Category.assoc, ← hf.w, reassoc_of% hx]) 𝔮 h𝔮
  refine ⟨R, inferInstance, φ, ψ, hf.lift (Spec.map φ ≫ Y'.fromSpecStalk (f' x)) p
    (by rw [Category.assoc, hpb]), hφ, hf.hom_ext ?_ ?_, hf.lift_fst _ _ _⟩
  · rw [Category.assoc, hf.lift_fst, ← Spec.map_comp_assoc, hψ, hx]
  · rw [Category.assoc, hf.lift_snd, hp]

/-- **Universally generalizing schemes over an affine base.** All base changes of a scheme `X` over
`Spec O` are generalizing over the base if the points of `X` with values in fields lift to domains
as follows. Let `A` be a local `O`-algebra, `k` a field over `A` and `g` a point of `X` over `k`.
Then for every prime `𝔮` of `A` in the kernel of `A → k` there are a domain `R` over `A`, in which
the kernel of `A → R` is `𝔮`, a homomorphism `f : R → k` of `A`-algebras, and a point of `X` over
`R` whose base change along `f` is `g`. -/
theorem Scheme.Hom.universally_generalizingMap_of_forall_exists_algHom_lift {O : Type u}
    [CommRing O] {X : Over (Spec (.of O))}
    (H : ∀ {A k : Type u} [CommRing A] [IsLocalRing A] [Field k] [Algebra O A] [Algebra A k]
      [Algebra O k] [IsScalarTower O A k] (𝔮 : Ideal A) [𝔮.IsPrime],
      𝔮 ≤ RingHom.ker (algebraMap A k) →
      ∀ g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O k))) ⟶ X,
      ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra A R) (_ : Algebra O R)
        (_ : IsScalarTower O A R) (f : R →ₐ[A] k)
        (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O R))) ⟶ X),
        RingHom.ker (algebraMap A R) = 𝔮 ∧
          Spec.map (CommRingCat.ofHom (f : R →+* k)) ≫ p.left = g.left) :
    (topologically GeneralizingMap).universally X.hom := by
  refine X.hom.universally_generalizingMap_of_forall_exists_lift
    fun {A _ k _} κ g b hg 𝔮 _ h𝔮 ↦ ?_
  obtain ⟨α, rfl⟩ := Spec.map_surjective b
  let : Algebra O A := α.hom.toAlgebra
  let : Algebra A k := κ.hom.toAlgebra
  let : Algebra O k := (κ.hom.comp α.hom).toAlgebra
  have : IsScalarTower O A k := .of_algebraMap_eq' rfl
  obtain ⟨R, _, _, _, _, _, f, p, hker, hp⟩ := H 𝔮 h𝔮 (Over.homMk g (by
    simp only [hg, Over.mk_hom, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]))
  refine ⟨.of R, inferInstance, CommRingCat.ofHom (algebraMap A R), CommRingCat.ofHom f, p.left,
    hker, CommRingCat.hom_ext f.comp_algebraMap, hp, (Over.w p).trans ?_⟩
  simp only [Over.mk_hom, ← Spec.map_comp, IsScalarTower.algebraMap_eq O A R,
    CommRingCat.ofHom_comp, RingHom.algebraMap_toAlgebra α.hom, CommRingCat.ofHom_hom]

end AlgebraicGeometry
