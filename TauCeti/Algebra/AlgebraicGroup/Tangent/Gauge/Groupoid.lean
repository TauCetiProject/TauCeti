/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Fiber

/-!
# The gauge groupoid of connections on the trivial torsor

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and
let `D` be an `R`-derivation of a commutative `R`-algebra `B`. The points `g ∈ G(B)` act on the
connections `D + A` on the trivial `G`-torsor over `B`, `A` a tangent vector in `Lie(G)(B)`, by
the gauge action `gauge g A = Ad g A - dlog g` (`Derivation.pointGauge`). The **gauge groupoid**
`Derivation.GaugeGroupoid D H` is its action groupoid: its objects are the connections, an arrow
`A ⟶ A'` is a point `g` with `gauge g A = A'`, the identity of `A` is `1`, the inverse of `g` is
`g⁻¹`, and the composite of `g : A ⟶ A'` followed by `h : A' ⟶ A''` is `h * g`. It is Mathlib's
`CategoryTheory.ActionCategory` of the gauge action, which is not an instance because it depends
on `D`; the declarations here state its API in terms of the gauge action.

The automorphism group of the connection `D + A` is its gauge stabilizer
(`Derivation.GaugeGroupoid.stabilizerMulEquivAut`); for the trivial connection `A = 0` this is the
group of horizontal points, those killed by `D` (`Derivation.mem_pointGaugeStabilizer_zero_iff`).
Two connections are isomorphic exactly when they lie in one gauge orbit.

Along an algebra map `φ : B → C` intertwining `D` with a derivation `D'` of `C`, applying `φ` to
connections and to points is a **base-change functor** `Derivation.GaugeGroupoid.map`, by
naturality of the gauge action (`Derivation.mapValue_pointGauge`). Base change preserves
identities and composites, and it is faithful along an injective `φ`. Along a jointly injective
family of base changes, an arrow is recovered from its base changes once its gauge transformation
is: since base change is injective on connections, a point whose base changes carry the base
changes of `A` to those of `A'` carries `A` to `A'`.

A homomorphism `G → G'` of affine groups, represented by `φ : H' →ₐc[R] H`, induces a
**change-of-group functor** `Derivation.GaugeGroupoid.mapDomain D φ`, which applies the
differential to connections and the homomorphism to gauge transformations. An object of its
homotopy fibre over a connection `A'` of `G'`, a **lift** of `A'`, is a connection `A` of `G`
together with a gauge transformation from the image of `A` to `A'`. When the differential is
bijective on `B`-valued tangent vectors, as for an isogeny with étale kernel, the isomorphism
classes of lifts are the left cosets of the image of `G(B)` in `G'(B)`
(`Derivation.GaugeGroupoid.isoClassesMapDomainFiberEquiv`), and the automorphism group of every
lift is the kernel of `G(B) → G'(B)` (`Derivation.GaugeGroupoid.autMapDomainFiberEquiv`). These
are lifts to the trivial `G`-torsor only.

For `B = R⸨t⸩` and `D = d/dt`, this is the groupoid of connections `d + A dt` on the trivial
`G`-torsor over the punctured formal disc, with the formal loop group `G(R⸨t⸩)` acting by gauge
transformations.

## Main definitions

* `Derivation.GaugeGroupoid D H`: the action groupoid of the gauge action.
* `Derivation.GaugeGroupoid.objEquiv D`: its objects are the connections.
* `Derivation.GaugeGroupoid.gauge f`: the gauge transformation labelling an arrow.
* `Derivation.GaugeGroupoid.homMk`: the arrow given by a gauge transformation.
* `Derivation.GaugeGroupoid.homEquiv`: arrows `A ⟶ A'` are the points carrying `A` to `A'`.
* `Derivation.GaugeGroupoid.stabilizerMulEquivAut`: the stabilizer of `A` is the automorphism
  group of `A`.
* `Derivation.GaugeGroupoid.map`: base change along an algebra map intertwining the derivations.
* `Derivation.GaugeGroupoid.mapDomain`: change of group along a homomorphism.
* `Derivation.GaugeGroupoid.mapDomainFiberMk`, `Derivation.GaugeGroupoid.mapDomainFiberHomMk`: the
  lifts of a connection and the arrows between them, given by gauge transformations.
* `Derivation.GaugeGroupoid.isoClassesMapDomainFiberEquiv`,
  `Derivation.GaugeGroupoid.autMapDomainFiberEquiv`: the isomorphism classes and the automorphisms
  of the lifts of a connection.

## Main results

* `Derivation.GaugeGroupoid.gauge_id`, `Derivation.GaugeGroupoid.gauge_comp`,
  `Derivation.GaugeGroupoid.gauge_inv`: identities, composites and inverses are labelled by `1`,
  products and inverses of points.
* `Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff`: two connections are isomorphic exactly
  when one is a gauge transform of the other.
* `Derivation.GaugeGroupoid.functor_ext`: a functor to the gauge groupoid is determined by its
  values on objects and the gauge transformations labelling the images of arrows.
* `Derivation.GaugeGroupoid.map_id`, `Derivation.GaugeGroupoid.map_comp`: base change is
  functorial.
* `Derivation.GaugeGroupoid.faithful_map`: base change along an injective map is faithful.
* `Derivation.GaugeGroupoid.mapDomain_id`, `Derivation.GaugeGroupoid.mapDomain_comp`,
  `Derivation.GaugeGroupoid.mapDomain_comp_map`: change of group is functorial and commutes with
  base change.
* `Derivation.GaugeGroupoid.exists_gauge_eq_and_map_map_eq`: along a jointly injective family of
  base changes, a point whose base changes label arrows between the base changes of two
  connections labels an arrow between them. This is the step from descent of points to descent of
  arrows.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3, (4.5), the action groupoid of the gauge action.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, (1.2-7).
-/

public section

open CategoryTheory TauCeti WithConv

namespace Derivation

variable {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B] (D : Derivation R B B)
  (H : Type*) [CommRing H] [HopfAlgebra R H]

/-- **The gauge groupoid** of the connections `D + A` on the trivial `G`-torsor over `B`: the
action groupoid of the gauge action of `G(B)`. An arrow `A ⟶ A'` is a point `g` with
`gauge g A = A'`. -/
abbrev GaugeGroupoid : Type _ :=
  @ActionCategory (WithConv (H →ₐ[R] B)) _ (Derivation R H (Bialgebra.CounitAlgebra R H B))
    (D.pointGaugeMulAction (H := H))

namespace GaugeGroupoid

variable {D H}

/-- The objects of the gauge groupoid are the connections `D + A`. -/
noncomputable def objEquiv (D : Derivation R B B) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) ≃ D.GaugeGroupoid H :=
  letI := D.pointGaugeMulAction (H := H)
  ActionCategory.objEquiv _ _

/-- The gauge transformation labelling an arrow of the gauge groupoid. -/
noncomputable def gauge {a b : D.GaugeGroupoid H} (f : a ⟶ b) : WithConv (H →ₐ[R] B) :=
  letI := D.pointGaugeMulAction (H := H)
  f.hom

/-- An arrow `a ⟶ b` of the gauge groupoid carries the connection of `a` to that of `b`. -/
@[simp]
theorem pointGauge_gauge {a b : D.GaugeGroupoid H} (f : a ⟶ b) :
    D.pointGauge (gauge f) ((objEquiv D).symm a) = (objEquiv D).symm b :=
  letI := D.pointGaugeMulAction (H := H)
  (D.pointGauge_smul_def (gauge f) _).symm.trans f.map_val

/-- Arrows of the gauge groupoid are determined by their gauge transformations. -/
@[ext]
theorem hom_ext {a b : D.GaugeGroupoid H} {f f' : a ⟶ b} (h : gauge f = gauge f') : f = f' :=
  letI := D.pointGaugeMulAction (H := H)
  Functor.Elements.hom_ext h

/-- The arrow `A ⟶ A'` of the gauge groupoid given by a point `g` with `gauge g A = A'`. -/
noncomputable def homMk {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (g : WithConv (H →ₐ[R] B)) (hg : D.pointGauge g A = A') :
    objEquiv (H := H) D A ⟶ objEquiv D A' :=
  letI := D.pointGaugeMulAction (H := H)
  Functor.Elements.homMk g ((D.pointGauge_smul_def g A).trans hg)

@[simp]
theorem gauge_homMk {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (g : WithConv (H →ₐ[R] B)) (hg : D.pointGauge g A = A') : gauge (homMk g hg) = g :=
  (rfl)

/-- **The arrows of the gauge groupoid** from `A` to `A'` are the points carrying `A` to `A'`. -/
noncomputable def homEquiv {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    (objEquiv (H := H) D A ⟶ objEquiv D A') ≃ {g : WithConv (H →ₐ[R] B) // D.pointGauge g A = A'}
    where
  toFun f := ⟨gauge f, by simpa using pointGauge_gauge f⟩
  invFun g := homMk g.val g.property
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

@[simp]
theorem coe_homEquiv_apply {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (f : objEquiv (H := H) D A ⟶ objEquiv D A') : (homEquiv f : WithConv (H →ₐ[R] B)) = gauge f :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (g : {g : WithConv (H →ₐ[R] B) // D.pointGauge g A = A'}) :
    homEquiv.symm g = homMk (D := D) g.val g.property :=
  (rfl)

/-- The identity arrow of a connection is the identity gauge transformation. -/
@[simp]
theorem gauge_id (a : D.GaugeGroupoid H) : gauge (𝟙 a) = 1 :=
  (rfl)

/-- The composite of `g : A ⟶ A'` followed by `h : A' ⟶ A''` is the gauge transformation
`h * g`. -/
@[simp]
theorem gauge_comp {a b c : D.GaugeGroupoid H} (f : a ⟶ b) (f' : b ⟶ c) :
    gauge (f ≫ f') = gauge f' * gauge f :=
  (rfl)

/-- An identity arrow written as `eqToHom` is labelled by the identity gauge transformation. -/
@[simp]
theorem gauge_eqToHom {a b : D.GaugeGroupoid H} (h : a = b) : gauge (eqToHom h) = 1 :=
  letI := D.pointGaugeMulAction (H := H)
  ActionCategory.eqToHom_hom h

/-- The inverse of an arrow is labelled by the inverse gauge transformation. -/
@[simp]
theorem gauge_inv {a b : D.GaugeGroupoid H} (f : a ⟶ b) : gauge (inv f) = (gauge f)⁻¹ :=
  letI := D.pointGaugeMulAction (H := H)
  ActionCategory.inv_hom (X := Derivation R H (Bialgebra.CounitAlgebra R H B)) f

/-- Two functors to the gauge groupoid are equal when they agree on objects and on the gauge
transformations labelling the images of arrows. -/
theorem functor_ext {E : Type*} [Category* E] {F G : E ⥤ D.GaugeGroupoid H}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b : E} (f : a ⟶ b), gauge (F.map f) = gauge (G.map f)) : F = G :=
  CategoryTheory.Functor.ext hobj fun _ _ f ↦ hom_ext <| by
    rw [gauge_comp, gauge_comp, gauge_eqToHom, gauge_eqToHom, one_mul, mul_one, hmap]

variable (D) in
/-- **The automorphisms of a connection** `D + A` in the gauge groupoid are its gauge
stabilizer. For the trivial connection `A = 0` these are the horizontal points
(`Derivation.mem_pointGaugeStabilizer_zero_iff`). -/
noncomputable def stabilizerMulEquivAut (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGaugeStabilizer A ≃* Aut (objEquiv (H := H) D A) :=
  letI := D.pointGaugeMulAction (H := H)
  (MulEquiv.subgroupCongr (D.stabilizer_pointGaugeMulAction A).symm).trans
    (ActionCategory.stabilizerMulEquivAut _ A)

@[simp]
theorem gauge_stabilizerMulEquivAut_hom (A : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (g : D.pointGaugeStabilizer A) :
    gauge (stabilizerMulEquivAut D A g).asIso.hom = g :=
  letI := D.pointGaugeMulAction (H := H)
  ActionCategory.stabilizerMulEquivAut_apply_hom_hom (G := WithConv (H →ₐ[R] B)) A
    (MulEquiv.subgroupCongr (D.stabilizer_pointGaugeMulAction A).symm g)

@[simp]
theorem coe_stabilizerMulEquivAut_symm_apply
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (e : Aut (objEquiv (H := H) D A)) :
    ((stabilizerMulEquivAut D A).symm e : WithConv (H →ₐ[R] B)) = gauge e.asIso.hom :=
  letI := D.pointGaugeMulAction (H := H)
  ActionCategory.coe_stabilizerMulEquivAut_symm_apply A e

/-- **Isomorphism classes are gauge orbits**: two connections are isomorphic in the gauge
groupoid exactly when one is a gauge transform of the other. -/
theorem isIsomorphic_objEquiv_iff {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    IsIsomorphic (objEquiv (H := H) D A) (objEquiv D A') ↔
      ∃ g : WithConv (H →ₐ[R] B), D.pointGauge g A = A' :=
  letI := D.pointGaugeMulAction (H := H)
  Groupoid.isIsomorphic_iff_nonempty_hom.trans <| ActionCategory.nonempty_hom_iff.trans <| by
    simp only [D.pointGauge_smul_def]

section Map

variable {C E : Type*} [CommRing C] [Algebra R C] [CommRing E] [Algebra R E]

/-- **Base change of the gauge groupoid** along an algebra map `φ : B → C` intertwining the
derivations `D` of `B` and `D'` of `C`: it sends the connection `A` to `φ ∘ A` and the gauge
transformation `g` to `φ ∘ g`. -/
noncomputable def map (φ : B →ₐ[R] C) (D' : Derivation R C C) (hφ : ∀ b, D' (φ b) = φ (D b)) :
    D.GaugeGroupoid H ⥤ D'.GaugeGroupoid H :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D'.pointGaugeMulAction (H := H)
  ActionCategory.map (AlgHom.mapValue φ)
    { toFun := mapValue φ
      map_smul' := fun g A => (congrArg (mapValue φ) (D.pointGauge_smul_def g A)).trans
        ((mapValue_pointGauge D φ D' hφ g A).trans (D'.pointGauge_smul_def _ _).symm) }

variable (φ : B →ₐ[R] C) (D' : Derivation R C C) (hφ : ∀ b, D' (φ b) = φ (D b))

/-- Base change sends the connection `A` to `φ ∘ A`. -/
@[simp]
theorem map_obj_objEquiv (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (map φ D' hφ).obj (objEquiv D A) = objEquiv D' (mapValue φ A) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D'.pointGaugeMulAction (H := H)
  ActionCategory.map_obj _ _ A

/-- Base change sends the connection of `X` to `φ` composed with it. -/
@[simp]
theorem objEquiv_symm_map_obj (X : D.GaugeGroupoid H) :
    (objEquiv D').symm ((map φ D' hφ).obj X) = mapValue φ ((objEquiv D).symm X) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D'.pointGaugeMulAction (H := H)
  ActionCategory.back_map_obj _ _ X

/-- Base change sends the gauge transformation `g` to `φ ∘ g`. -/
@[simp]
theorem gauge_map {a b : D.GaugeGroupoid H} (f : a ⟶ b) :
    gauge ((map φ D' hφ).map f) = AlgHom.mapValue φ (gauge f) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D'.pointGaugeMulAction (H := H)
  ActionCategory.map_map_hom _ _ f

variable (D H) in
/-- Base change along the identity is the identity functor. -/
theorem map_id :
    map (H := H) (AlgHom.id R B) D (fun b => by rw [AlgHom.id_apply, AlgHom.id_apply]) =
      𝟭 (D.GaugeGroupoid H) := by
  refine functor_ext (fun a => ?_) fun f => ?_
  · obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
    simp [mapValue_id]
  · simp

/-- Base change is compatible with composition of algebra maps. -/
theorem map_comp (ψ : C →ₐ[R] E) (D'' : Derivation R E E) (hψ : ∀ c, D'' (ψ c) = ψ (D' c)) :
    map (H := H) φ D' hφ ⋙ map ψ D'' hψ =
      map (ψ.comp φ) D'' (fun b => by rw [AlgHom.comp_apply, hψ, hφ, AlgHom.comp_apply]) := by
  refine functor_ext (fun a => ?_) fun f => ?_
  · obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
    simp [mapValue_comp]
  · simp [AlgHom.mapValue_apply, AlgHom.comp_assoc]

/-- Base change along an injective algebra map is faithful. -/
theorem faithful_map (hφinj : Function.Injective φ) : (map (H := H) φ D' hφ).Faithful :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D'.pointGaugeMulAction (H := H)
  ActionCategory.faithful_map _ _ (AlgHom.mapValue_injective hφinj)

end Map

section MapDomain

variable {H' : Type*} [CommRing H'] [HopfAlgebra R H'] (D) (φ : H' →ₐc[R] H)

/-- **Change of group for the gauge groupoid** along the homomorphism `G → G'` represented by
`φ : H' →ₐc[R] H`: it sends the connection `A` to its image under the differential and the gauge
transformation `g ∈ G(B)` to its image in `G'(B)`. -/
noncomputable def mapDomain : D.GaugeGroupoid H ⥤ D.GaugeGroupoid H' :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.map (BialgHom.mapDomain φ)
    { toFun := derivationComp (B := B) φ
      map_smul' := fun g A => (congrArg _ (D.pointGauge_smul_def g A)).trans
        ((D.derivationComp_pointGauge φ g A).trans (D.pointGauge_smul_def _ _).symm) }

/-- Change of group sends the connection `A` to its image under the differential. -/
@[simp]
theorem mapDomain_obj_objEquiv (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (mapDomain D φ).obj (objEquiv D A) = objEquiv D (derivationComp (B := B) φ A) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.map_obj _ _ A

/-- Change of group sends the connection of `X` to its image under the differential. -/
@[simp]
theorem objEquiv_symm_mapDomain_obj (X : D.GaugeGroupoid H) :
    (objEquiv D).symm ((mapDomain D φ).obj X) =
      derivationComp (B := B) φ ((objEquiv D).symm X) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.back_map_obj _ _ X

/-- Change of group sends the gauge transformation `g` to its image in `G'(B)`. -/
@[simp]
theorem gauge_mapDomain_map {a b : D.GaugeGroupoid H} (f : a ⟶ b) :
    gauge ((mapDomain D φ).map f) = BialgHom.mapDomain φ (gauge f) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.map_map_hom _ _ f

/-- Change of group along a homomorphism that is injective on `B`-points is faithful. -/
theorem faithful_mapDomain (h : Function.Injective (BialgHom.mapDomain (A := B) φ)) :
    (mapDomain D φ).Faithful :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.faithful_map _ _ h

variable (H) in
/-- Change of group along the identity is the identity functor. -/
@[simp]
theorem mapDomain_id : mapDomain D (BialgHom.id R H) = 𝟭 (D.GaugeGroupoid H) := by
  refine functor_ext (fun a => ?_) fun f => ?_
  · obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
    simp
  · simp

/-- Change of group is compatible with composition of homomorphisms. -/
theorem mapDomain_comp {H'' : Type*} [CommRing H''] [HopfAlgebra R H'']
    (ψ : H'' →ₐc[R] H') :
    mapDomain D φ ⋙ mapDomain D ψ = mapDomain D (φ.comp ψ) := by
  refine functor_ext (fun a => ?_) fun f => ?_
  · obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
    simp [derivationComp_comp]
  · simp [BialgHom.mapDomain_comp]

/-- Change of group commutes with base change. -/
theorem mapDomain_comp_map {C : Type*} [CommRing C] [Algebra R C]
    (ψ : B →ₐ[R] C) (D' : Derivation R C C) (hψ : ∀ b, D' (ψ b) = ψ (D b)) :
    mapDomain D φ ⋙ map ψ D' hψ = map ψ D' hψ ⋙ mapDomain D' φ := by
  refine functor_ext (fun a => ?_) fun f => ?_
  · obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
    simp [mapValue_derivationComp]
  · simp [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, AlgHom.comp_assoc]

end MapDomain

section Fiber

variable {H' : Type*} [CommRing H'] [HopfAlgebra R H'] {φ : H' →ₐc[R] H}

/-- **The lift `(A, k)`** of the connection `A'` given by a connection `A` and a gauge
transformation `k` carrying the image of `A` to `A'`. -/
noncomputable def mapDomainFiberMk {A' : Derivation R H' (Bialgebra.CounitAlgebra R H' B)}
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (k : WithConv (H' →ₐ[R] B))
    (h : D.pointGauge k (derivationComp (B := B) φ A) = A') :
    CostructuredArrow (mapDomain D φ) (objEquiv D A') :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrowMk A k ((D.pointGauge_smul_def k _).trans h)

@[simp]
theorem mapDomainFiberMk_left {A' : Derivation R H' (Bialgebra.CounitAlgebra R H' B)}
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (k : WithConv (H' →ₐ[R] B))
    (h : D.pointGauge k (derivationComp (B := B) φ A) = A') :
    (mapDomainFiberMk A k h).left = objEquiv D A :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrowMk_left A k ((D.pointGauge_smul_def k _).trans h)

@[simp]
theorem gauge_mapDomainFiberMk_hom {A' : Derivation R H' (Bialgebra.CounitAlgebra R H' B)}
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (k : WithConv (H' →ₐ[R] B))
    (h : D.pointGauge k (derivationComp (B := B) φ A) = A') :
    gauge (mapDomainFiberMk A k h).hom = k :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrowMk_hom_hom A k ((D.pointGauge_smul_def k _).trans h)

/-- An arrow of lifts `(A, k) ⟶ (A', k')` with gauge transformation `g` satisfies `k' * φ(g) = k`,
where `φ(g)` is the image of `g` in `G'(B)`. -/
theorem gauge_hom_mul_mapDomain_gauge_left {c : D.GaugeGroupoid H'}
    {a b : CostructuredArrow (mapDomain D φ) c} (f : a ⟶ b) :
    gauge b.hom * BialgHom.mapDomain φ (gauge f.left) = gauge a.hom :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrow_hom_mul f

/-- Along a homomorphism with injective differential, a point `g` of `G(B)` with `k' * φ(g) = k`,
where `φ(g)` is its image in `G'(B)`, is an arrow of lifts `(A, k) ⟶ (A', k')`. -/
noncomputable def mapDomainFiberHomMk (hφ : Function.Injective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} {a b : CostructuredArrow (mapDomain D φ) c}
    (g : WithConv (H →ₐ[R] B)) (hg : gauge b.hom * BialgHom.mapDomain φ g = gauge a.hom) : a ⟶ b :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrowHomMk hφ g hg

@[simp]
theorem gauge_mapDomainFiberHomMk_left (hφ : Function.Injective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} {a b : CostructuredArrow (mapDomain D φ) c}
    (g : WithConv (H →ₐ[R] B)) (hg : gauge b.hom * BialgHom.mapDomain φ g = gauge a.hom) :
    gauge (mapDomainFiberHomMk hφ g hg).left = g :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.costructuredArrowHomMk_left_hom hφ g hg

/-- Two lifts of a connection along a homomorphism with injective differential are isomorphic
exactly when their gauge transformations lie in the same left coset of the image of
`G(B) → G'(B)`. -/
theorem isIsomorphic_mapDomainFiber_iff (hφ : Function.Injective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} {a b : CostructuredArrow (mapDomain D φ) c} :
    IsIsomorphic a b ↔
      (gauge a.hom : WithConv (H' →ₐ[R] B) ⧸ (BialgHom.mapDomain (A := B) φ).range) =
        gauge b.hom :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.isIsomorphic_costructuredArrow_iff hφ

/-- **Isomorphism classes of lifts of a connection** along a homomorphism with bijective
differential are the left cosets of the image of `G(B) → G'(B)`. The class of a lift is the coset
of its gauge transformation. -/
noncomputable def isoClassesMapDomainFiberEquiv
    (hφ : Function.Bijective (derivationComp (B := B) φ)) (c : D.GaugeGroupoid H') :
    _root_.Quotient (isIsomorphicSetoid (CostructuredArrow (mapDomain D φ) c)) ≃
      WithConv (H' →ₐ[R] B) ⧸ (BialgHom.mapDomain (A := B) φ).range :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.isoClassesCostructuredArrowEquiv c hφ

@[simp]
theorem isoClassesMapDomainFiberEquiv_mk (hφ : Function.Bijective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} (a : CostructuredArrow (mapDomain D φ) c) :
    isoClassesMapDomainFiberEquiv hφ c ⟦a⟧ = QuotientGroup.mk (gauge a.hom) :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.isoClassesCostructuredArrowEquiv_mk hφ a

/-- **The automorphism group of a lift** of a connection along a homomorphism with injective
differential is the kernel of `G(B) → G'(B)`. -/
noncomputable def autMapDomainFiberEquiv (hφ : Function.Injective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} (a : CostructuredArrow (mapDomain D φ) c) :
    Aut a ≃* (BialgHom.mapDomain (A := B) φ).ker :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.autCostructuredArrowEquiv hφ a

@[simp]
theorem coe_autMapDomainFiberEquiv_apply (hφ : Function.Injective (derivationComp (B := B) φ))
    {c : D.GaugeGroupoid H'} {a : CostructuredArrow (mapDomain D φ) c} (e : Aut a) :
    (autMapDomainFiberEquiv hφ a e : WithConv (H →ₐ[R] B)) = gauge e.asIso.hom.left :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.coe_autCostructuredArrowEquiv_apply hφ e

@[simp]
theorem gauge_autMapDomainFiberEquiv_symm_apply_hom_left
    (hφ : Function.Injective (derivationComp (B := B) φ)) {c : D.GaugeGroupoid H'}
    {a : CostructuredArrow (mapDomain D φ) c} (g : (BialgHom.mapDomain (A := B) φ).ker) :
    gauge ((autMapDomainFiberEquiv hφ a).symm g).asIso.hom.left = g :=
  letI := D.pointGaugeMulAction (H := H)
  letI := D.pointGaugeMulAction (H := H')
  ActionCategory.autCostructuredArrowEquiv_symm_apply_hom_left_hom hφ g

end Fiber

section Descent

/-- **Arrows from compatible base changes.** Let `φ i : B → C i` be a jointly injective family of
algebra maps intertwining `D` with derivations `D' i`, and let `f i` be arrows between the base
changes of `a` and `b` along `φ i`. If the gauge transformations of all the `f i` are the base
changes of one point `g ∈ G(B)`, then `g` labels an arrow `a ⟶ b` whose base changes are the
`f i`. -/
theorem exists_gauge_eq_and_map_map_eq {ι : Type*} {C : ι → Type*} [∀ i, CommRing (C i)]
    [∀ i, Algebra R (C i)] (φ : ∀ i, B →ₐ[R] C i) (D' : ∀ i, Derivation R (C i) (C i))
    (hφ : ∀ i b, D' i (φ i b) = φ i (D b)) (hφinj : ∀ x y, (∀ i, φ i x = φ i y) → x = y)
    {a b : D.GaugeGroupoid H} (f : ∀ i, (map (φ i) (D' i) (hφ i)).obj a ⟶ (map _ _ (hφ i)).obj b)
    (g : WithConv (H →ₐ[R] B)) (hg : ∀ i, AlgHom.mapValue (φ i) g = gauge (f i)) :
    ∃ f₀ : a ⟶ b, gauge f₀ = g ∧ ∀ i, (map (φ i) (D' i) (hφ i)).map f₀ = f i := by
  obtain ⟨A, rfl⟩ := (objEquiv D).surjective a
  obtain ⟨A', rfl⟩ := (objEquiv D).surjective b
  have hA : D.pointGauge g A = A' := by
    refine eq_of_forall_mapValue_eq φ hφinj fun i => ?_
    have h := pointGauge_gauge (f i)
    rw [objEquiv_symm_map_obj, objEquiv_symm_map_obj, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, ← hg i] at h
    rw [mapValue_pointGauge D (φ i) (D' i) (hφ i), h]
  exact ⟨homMk g hA, gauge_homMk g hA, fun i => hom_ext (by rw [gauge_map, gauge_homMk, hg i])⟩

end Descent

end GaugeGroupoid

end Derivation
