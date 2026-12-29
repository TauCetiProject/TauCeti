/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.GroupTheory.CrossedCocycle.Coaction
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite sets that determine the stabilizer of a crossed cocycle

Let a monoid `Γ` act on a group functor `N` on commutative algebras over a commutative ring `k`,
and let `c` be a crossed cocycle of `Γ` with values in `N(k)`. The group functor `N` acts on the
crossed cocycles by gauge transformations. A subset `S` of `Γ` *determines the stabilizer* of `c`
if each gauge transformation that fixes the values of `c` on `S` fixes `c`. The gauge
transformations have coefficients in all `k`-algebras, so the condition says that the group functor
of the stabilizer of `c` is the group functor of the stabilizer of the restriction of `c` to `S`.

If `N` is the functor of points of an affine group `Spec H` with `H` Noetherian, then a finite
subset is sufficient: the elements of `S` give ideals of `H`, and the sum of all these ideals is
finitely generated. In the reconstruction of a parameter from its invariants, one makes this finite
subset larger until the tuple of the values of `c` has a closed orbit.

## Main definitions

* `TauCeti.crossedCocycleFunctor.mapCocycle`: the extension of the coefficients of a crossed
  cocycle to a `k`-algebra.
* `TauCeti.crossedCocycleFunctor.DeterminesStabilizer`: a subset determines the stabilizer.

## Main results

* `TauCeti.crossedCocycleFunctor.mapCocycle_pointsFunctor`: the comparison with
  `TauCeti.CommHopfAlgCat.mapCocycle`.
* `TauCeti.crossedCocycleFunctor.DeterminesStabilizer.smul_eq`: the case of rational gauge
  transformations.
* `TauCeti.crossedCocycleFunctor.DeterminesStabilizer.mono`: larger subsets also determine the
  stabilizer.
* `TauCeti.crossedCocycleFunctor.determinesStabilizer_smul_iff`: invariance under gauge
  transformations.
* `TauCeti.crossedCocycleFunctor.DeterminesStabilizer.comapOfEq`: restriction along a homomorphism.
* `TauCeti.crossedCocycleFunctor.pointAct_ofId_comp_eq_iff`: a point of a group fixes the point of
  `c` in the scheme of crossed cocycles if and only if its gauge transformation fixes `c`.
* `TauCeti.crossedCocycleFunctor.exists_finset_determinesStabilizer`: the existence of a finite
  subset that determines the stabilizer.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 11.7.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Section 4.
-/

public section

open CategoryTheory WithConv

universe u w w' b

namespace TauCeti

namespace crossedCocycleFunctor

section DeterminesStabilizer

variable {k : Type u} [CommRing k] (N : CommAlgCat.{u} k ⥤ GrpCat.{b}) {Γ : Type w} [Monoid Γ]
  (φ : ∀ R, Γ →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (γ : Γ) (n : N.obj R),
    N.map f (φ R γ n) = φ T γ (N.map f n))

/-- The extension of the coefficients of a crossed cocycle with values in `N(k)` to a `k`-algebra
`T`. It is a crossed cocycle with values in `N(T)`. For the points of an affine group with a given
action on its coordinate ring, this is `TauCeti.CommHopfAlgCat.mapCocycle`, by
`mapCocycle_pointsFunctor`. -/
def mapCocycle (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) : CrossedCocycle (φ T) :=
  c.map (N.map (CommAlgCat.ofHom (Algebra.ofId k T))).hom (hφ _)

/-- The functor of crossed cocycles sends the structure map `k ⟶ T` to the extension of the
coefficients. -/
theorem map_ofId_eq_mapCocycle (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) :
    (crossedCocycleFunctor N φ hφ).map (CommAlgCat.ofHom (Algebra.ofId k T)) c =
      mapCocycle N φ hφ c T :=
  crossedCocycleFunctor_map_eq_map N φ hφ _ c

/-- The values of the extension are the images of the values. -/
@[simp]
theorem mapCocycle_apply (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) (γ : Γ) :
    mapCocycle N φ hφ c T γ = N.map (CommAlgCat.ofHom (Algebra.ofId k T)) (c γ) :=
  c.map_apply _ _ γ

/-- The extension of the unit crossed cocycle is the unit. -/
@[simp]
theorem mapCocycle_one (T : CommAlgCat.{u} k) :
    mapCocycle N φ hφ (1 : CrossedCocycle (φ (.of k k))) T = 1 :=
  CrossedCocycle.map_one _ _

/-- The extension of the coefficients to `k` itself does nothing. -/
@[simp]
theorem mapCocycle_self (c : CrossedCocycle (φ (.of k k))) :
    mapCocycle N φ hφ c (.of k k) = c :=
  CrossedCocycle.ext fun γ ↦ by simp

/-- The extension of the coefficients sends the gauge transform by `n` to the gauge transform by
the image of `n`. -/
@[simp]
theorem mapCocycle_smul (n : N.obj (.of k k)) (c : CrossedCocycle (φ (.of k k)))
    (T : CommAlgCat.{u} k) :
    mapCocycle N φ hφ (n • c) T =
      N.map (CommAlgCat.ofHom (Algebra.ofId k T)) n • mapCocycle N φ hφ c T :=
  CrossedCocycle.map_smul _ _ n c

/-- A homomorphism `R ⟶ T` sends the extension to `R` to the extension to `T`. -/
@[simp]
theorem map_mapCocycle (c : CrossedCocycle (φ (.of k k))) {R T : CommAlgCat.{u} k} (f : R ⟶ T) :
    (mapCocycle N φ hφ c R).map (N.map f).hom (hφ f) = mapCocycle N φ hφ c T := by
  have h : CommAlgCat.ofHom (Algebra.ofId k R) ≫ f = CommAlgCat.ofHom (Algebra.ofId k T) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact CrossedCocycle.ext fun γ ↦ by simp [← h]

/-- A set `S` of elements of `Γ` **determines the stabilizer** of a crossed cocycle `c` if each
gauge transformation that fixes the values of `c` on `S` fixes `c`. The gauge transformations have
coefficients in an arbitrary `k`-algebra `T`, so this is a condition on the stabilizers as group
functors, and not only on their rational points. -/
def DeterminesStabilizer (c : CrossedCocycle (φ (.of k k))) (S : Set Γ) : Prop :=
  ∀ (T : CommAlgCat.{u} k) (n : N.obj T),
    (∀ γ ∈ S, (n • mapCocycle N φ hφ c T) γ = mapCocycle N φ hφ c T γ) →
      n • mapCocycle N φ hφ c T = mapCocycle N φ hφ c T

/-- For the points of an affine group with an action `ρ` on its coordinate ring, the extension of
the coefficients is `TauCeti.CommHopfAlgCat.mapCocycle`. -/
@[simp]
theorem mapCocycle_pointsFunctor {H : _root_.CommHopfAlgCat.{b} k} (ρ : Γ →* Aut H)
    (c : CrossedCocycle (CommHopfAlgCat.pointsAction ρ k)) (T : CommAlgCat.{u} k) :
    mapCocycle (HopfAlgebra.pointsFunctor (R := k) (H := H))
        (fun S ↦ CommHopfAlgCat.pointsAction ρ S)
        (fun _ _ f γ x ↦ CommHopfAlgCat.mapValue_pointsAction ρ f.hom γ x) c T =
      CommHopfAlgCat.mapCocycle c T :=
  CrossedCocycle.ext fun γ ↦ by
    have h₁ : (HopfAlgebra.pointsFunctor (R := k) (H := H)).map
        (CommAlgCat.ofHom (Algebra.ofId k T)) (c γ) = AlgHom.mapValue (Algebra.ofId k T) (c γ) :=
      HopfAlgebra.pointsFunctor_map_eq_mapValue _ _
    have h₂ := CommHopfAlgCat.mapCocycle_apply c T γ
    exact (mapCocycle_apply (HopfAlgebra.pointsFunctor (R := k) (H := H))
      (fun S ↦ CommHopfAlgCat.pointsAction ρ S) _ c T γ).trans (h₁.trans h₂.symm)

variable {N φ hφ}

/-- The definition of `DeterminesStabilizer`. -/
theorem determinesStabilizer_iff {c : CrossedCocycle (φ (.of k k))} {S : Set Γ} :
    DeterminesStabilizer N φ hφ c S ↔ ∀ (T : CommAlgCat.{u} k) (n : N.obj T),
      (∀ γ ∈ S, (n • mapCocycle N φ hφ c T) γ = mapCocycle N φ hφ c T γ) →
        n • mapCocycle N φ hφ c T = mapCocycle N φ hφ c T :=
  .rfl

/-- The set of all elements determines the stabilizer. -/
theorem determinesStabilizer_univ (c : CrossedCocycle (φ (.of k k))) :
    DeterminesStabilizer N φ hφ c Set.univ :=
  fun _ _ hn ↦ CrossedCocycle.ext fun γ ↦ hn γ (Set.mem_univ γ)

/-- If `S` determines the stabilizer of `c`, then a rational gauge transformation that fixes the
values of `c` on `S` fixes `c`. -/
theorem DeterminesStabilizer.smul_eq {c : CrossedCocycle (φ (.of k k))} {S : Set Γ}
    (h : DeterminesStabilizer N φ hφ c S) {n : N.obj (.of k k)}
    (hn : ∀ γ ∈ S, (n • c) γ = c γ) : n • c = c := by
  simpa using h (.of k k) n (by simpa using hn)

/-- A set that contains a set which determines the stabilizer also determines it. -/
theorem DeterminesStabilizer.mono {c : CrossedCocycle (φ (.of k k))} {S S' : Set Γ}
    (h : DeterminesStabilizer N φ hφ c S) (hS : S ⊆ S') : DeterminesStabilizer N φ hφ c S' :=
  fun T n hn ↦ h T n fun γ hγ ↦ hn γ (hS hγ)

/-- A set determines the stabilizer of a gauge transform `n • c` if and only if it determines the
stabilizer of `c`. -/
@[simp]
theorem determinesStabilizer_smul_iff (n : N.obj (.of k k)) {c : CrossedCocycle (φ (.of k k))}
    {S : Set Γ} : DeterminesStabilizer N φ hφ (n • c) S ↔ DeterminesStabilizer N φ hφ c S := by
  have key (n : N.obj (.of k k)) {c : CrossedCocycle (φ (.of k k))}
      (h : DeterminesStabilizer N φ hφ c S) : DeterminesStabilizer N φ hφ (n • c) S := by
    intro T m hm
    rw [mapCocycle_smul] at hm ⊢
    set x := N.map (CommAlgCat.ofHom (Algebra.ofId k T)) n
    -- If `m` fixes the values of `x • c` on `S`, then `x⁻¹ * m * x` fixes the values of `c`.
    have hc := h T (x⁻¹ * m * x) fun γ hγ ↦ by
      rw [mul_smul, mul_smul, CrossedCocycle.smul_apply, hm γ hγ, ← CrossedCocycle.smul_apply,
        inv_smul_smul]
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
  exact ⟨fun h ↦ by simpa using key n⁻¹ h, key n⟩

section Restrict

variable {Δ : Type w'} [Monoid Δ] {ψ : ∀ R, Δ →* MulAut (N.obj R)}
  {hψ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (δ : Δ) (n : N.obj R),
    N.map f (ψ R δ n) = ψ T δ (N.map f n)}
  (f : Δ →* Γ) (hf : ∀ R, (φ R).comp f = ψ R)

/-- Restriction to `Δ` commutes with the extension of the coefficients. -/
theorem mapCocycle_comapOfEq (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) :
    mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T = (mapCocycle N φ hφ c T).comapOfEq f (hf T) :=
  (c.comapOfEq_map f (hf _) (hf T) _ (hφ _)).symm

/-- The extension of a restriction to `Δ` has the values of the extension. -/
theorem mapCocycle_comapOfEq_apply (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k)
    (δ : Δ) :
    mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T δ = mapCocycle N φ hφ c T (f δ) := by
  rw [mapCocycle_comapOfEq (hφ := hφ), CrossedCocycle.comapOfEq_apply]

/-- The gauge transform of a restriction to `Δ` has the values of the gauge transform. -/
theorem smul_mapCocycle_comapOfEq_apply (c : CrossedCocycle (φ (.of k k))) {T : CommAlgCat.{u} k}
    (n : N.obj T) (δ : Δ) :
    (n • mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T) δ = (n • mapCocycle N φ hφ c T) (f δ) := by
  rw [mapCocycle_comapOfEq (hφ := hφ), ← CrossedCocycle.comapOfEq_smul,
    CrossedCocycle.comapOfEq_apply]

/-- Let `c` be a crossed cocycle of `Γ`, and let `f : Δ →* Γ` be a homomorphism. If a set in the
image of `S'` under `f` determines the stabilizer of `c`, then `S'` determines the stabilizer of the
restriction of `c` along `f`. -/
theorem DeterminesStabilizer.comapOfEq {c : CrossedCocycle (φ (.of k k))} {S : Set Γ}
    (h : DeterminesStabilizer N φ hφ c S) {S' : Set Δ} (hS : S ⊆ f '' S') :
    DeterminesStabilizer N ψ hψ (c.comapOfEq f (hf _)) S' := by
  intro T n hn
  have hc : n • mapCocycle N φ hφ c T = mapCocycle N φ hφ c T := h T n fun γ hγ ↦ by
    obtain ⟨δ, hδ, rfl⟩ := hS hγ
    rw [← smul_mapCocycle_comapOfEq_apply (hψ := hψ) f hf, hn δ hδ,
      mapCocycle_comapOfEq_apply (hφ := hφ)]
  exact CrossedCocycle.ext fun δ ↦ by
    rw [smul_mapCocycle_comapOfEq_apply (hφ := hφ) f hf, hc,
      mapCocycle_comapOfEq_apply (hφ := hφ)]

end Restrict

end DeterminesStabilizer

section Gauge

open ComoduleAlgebra

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type w} [Monoid Q]
  (N : CommAlgCat.{u} k ⥤ GrpCat.{u}) (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)

/-- **The stabilizer of a point of the scheme of crossed cocycles is the stabilizer for the gauge
action.** A point `g` of `Spec H` with values in `T` fixes the point of `c` in the scheme of crossed
cocycles if and only if the gauge transformation by `ν g` fixes the extension of `c` to `T`. -/
theorem pointAct_ofId_comp_eq_iff {Δ : Type w'} [Monoid Δ] (η : Δ →* Q)
    {A : CommAlgCat.{u} k} (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
    (c : CrossedCocycle ((φ (.of k k)).comp η)) (T : CommAlgCat.{u} k) (g : WithConv (H →ₐ[k] T)) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    ((Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom).pointAct g =
        (Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom ↔
      (ν.app T).hom g •
          mapCocycle N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T =
        mapCocycle N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  set d := mapCocycle N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T
  have h : (Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom =
      ((e.homEquiv (Y := T)).symm d).hom :=
    congrArg CommAlgCat.Hom.hom ((e.homEquiv_symm_comp c (CommAlgCat.ofHom _)).trans <|
      congrArg (e.homEquiv (Y := T)).symm <| map_ofId_eq_mapCocycle N (fun R ↦ (φ R).comp η)
        (fun _ _ f δ n ↦ hφ f (η δ) n) c T)
  rw [h, NaturalAction.pointAct_toComoduleAlgebra, gaugeAction_act_homEquiv_symm]
  refine (CommAlgCat.hom_ext_iff.symm.trans (e.homEquiv (Y := T)).symm.injective.eq_iff).trans ?_
  exact (inv_smul_eq_iff (g := (ν.app T).hom g) (a := d) (b := d)).trans eq_comm

end Gauge

section Points

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {Γ : Type w} [Monoid Γ]
  {φ : ∀ R, Γ →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (γ : Γ) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R γ n) = φ T γ (𝐏[k, H].map f n)}

/-- **Finitely many values determine the stabilizer.** Let `H` be Noetherian, for example of finite
type over a field. For each crossed cocycle `c` of a monoid `Γ` with values in the rational points
of `Spec H` there is a finite subset of `Γ` that determines the stabilizer of `c`. -/
theorem exists_finset_determinesStabilizer [IsNoetherianRing H]
    (c : CrossedCocycle (φ (.of k k))) :
    ∃ S : Finset Γ, DeterminesStabilizer 𝐏[k, H] φ hφ c S := by
  classical
  -- The difference of the coordinates of `u • c` and `c`, for the universal point `u` of `Spec H`.
  let u : 𝐏[k, H].obj (.of k H) := toConv (AlgHom.id k H)
  let F (n : 𝐏[k, H].obj (.of k H)) (x : Γ × H) : H :=
    WithConv.ofConv (A := H →ₐ[k] H) ((n • mapCocycle 𝐏[k, H] φ hφ c (.of k H)) x.1) x.2
  let d (x : Γ × H) : H := F u x - F 1 x
  obtain ⟨s, hs, hd⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := H) (Set.range d)).1
    (IsNoetherian.noetherian _)
  obtain ⟨t, rfl⟩ := Finset.subset_range_iff.1 hs
  refine ⟨t.image Prod.fst, fun T g hg ↦ CrossedCocycle.ext fun γ ↦ ?_⟩
  let p : CommAlgCat.of k H ⟶ T := CommAlgCat.ofHom (WithConv.ofConv (A := H →ₐ[k] T) g)
  have hu : 𝐏[k, H].map p u = g :=
    (HopfAlgebra.mapPoints_toConv p (AlgHom.id k H)).trans (WithConv.ext (AlgHom.comp_id _))
  have hmap (n : 𝐏[k, H].obj (.of k H)) (γ : Γ) :
      𝐏[k, H].map p ((n • mapCocycle 𝐏[k, H] φ hφ c (.of k H)) γ) =
        (𝐏[k, H].map p n • mapCocycle 𝐏[k, H] φ hφ c T) γ := by
    rw [← map_mapCocycle _ _ _ c p]
    exact (CrossedCocycle.map_apply _ (hφ p) _ γ).symm.trans
      (DFunLike.congr_fun (CrossedCocycle.map_smul _ (hφ p) n _) γ)
  -- At the point `g` the coordinates of `u • c` are those of `g • c`.
  have hF (n : 𝐏[k, H].obj (.of k H)) (x : Γ × H) : p.hom (F n x) =
      WithConv.ofConv (A := H →ₐ[k] T)
        ((𝐏[k, H].map p n • mapCocycle 𝐏[k, H] φ hφ c T) x.1) x.2 :=
    (HopfAlgebra.pointsFunctor_map_apply_apply p _ x.2).symm.trans
      (congrArg (fun y : WithConv (H →ₐ[k] T) ↦ y.ofConv x.2) (hmap n x.1))
  have hp (x : Γ × H) : p.hom (d x) = 0 ↔
      WithConv.ofConv (A := H →ₐ[k] T) ((g • mapCocycle 𝐏[k, H] φ hφ c T) x.1) x.2 =
        WithConv.ofConv (A := H →ₐ[k] T) (mapCocycle 𝐏[k, H] φ hφ c T x.1) x.2 := by
    rw [map_sub, sub_eq_zero, hF, hF, hu, map_one, one_smul]
  have hker : Ideal.span (Set.range d) ≤ RingHom.ker (p.hom : H →+* T) := by
    refine hd.le.trans (Ideal.span_le.2 fun y hy ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine (hp x).2 (congrArg (fun y ↦ WithConv.ofConv (A := H →ₐ[k] T) y x.2) (hg x.1 ?_))
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
  exact WithConv.ext (AlgHom.ext fun h ↦ (hp (γ, h)).1 (hker (Ideal.subset_span ⟨_, rfl⟩)))

end Points

end crossedCocycleFunctor

end TauCeti
