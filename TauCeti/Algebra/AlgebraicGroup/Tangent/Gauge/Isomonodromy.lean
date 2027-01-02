/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
import TauCeti.CategoryTheory.Groupoid.Basic

/-!
# The isomonodromy groupoid of a family of connections

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, let `D`
be an `R`-derivation of a commutative `R`-algebra `B`, and let `c x`, for `x : X`, be a family of
connections `D + c x` on the trivial `G`-torsor over `B`. The **isomonodromy groupoid** of the
family (`Derivation.IsomonodromyGroupoid`) has the parameters `x : X` as objects, and its arrows
`x ⟶ y` are the points `g ∈ G(B)` with `gauge g (c x) = c y`, that is, *all* isomorphisms of the
underlying connections. The composite of `g : x ⟶ y` followed by `h : y ⟶ z` is `h * g`.

Equivalently it is the pullback of the gauge groupoid along `c`. So the comparison functor to the
gauge groupoid (`Derivation.IsomonodromyGroupoid.toGaugeGroupoid`) is fully faithful by
construction, and it is an equivalence exactly when every connection is isomorphic to a member of
the family. Parameters `x ≠ y` with `c x = c y` remain distinct objects, joined by the arrow `1`.

For the family of opers on the trivial torsor this is the groupoid `Isom_Op` of Frenkel and
Gaitsgory before opers are identified along oper isomorphisms. Its arrows need not preserve the oper
structures; see `TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy`.

## Main definitions

* `Derivation.IsomonodromyGroupoid D c`: the isomonodromy groupoid of the family `c`.
* `Derivation.IsomonodromyGroupoid.homEquiv`: the arrows as gauge transformations.
* `Derivation.IsomonodromyGroupoid.stabilizerMulEquivAut`: the automorphism group of `x` is the
  gauge stabilizer of `c x`.
* `Derivation.IsomonodromyGroupoid.toGaugeGroupoid`: the comparison with the gauge groupoid, and
  `Derivation.IsomonodromyGroupoid.fullyFaithfulToGaugeGroupoid`.
* `Derivation.IsomonodromyGroupoid.ofGaugeGroupoid`: the quasi-inverse of the comparison given by a
  choice, for every connection, of a gauge equivalent member of the family.
* `Derivation.IsomonodromyGroupoid.gaugeMem S`: the arrows whose gauge transformation belongs to a
  subgroup `S` of `G(B)`. They form a wide subgroupoid.
* `Derivation.IsomonodromyGroupoid.reindex`: the functor given by a map of parameters.
* `Derivation.IsomonodromyGroupoid.map`: base change along an algebra map intertwining the
  derivations.

## Main results

* `Derivation.IsomonodromyGroupoid.essSurj_toGaugeGroupoid_iff`: when the comparison is essentially
  surjective.
* `Derivation.IsomonodromyGroupoid.essSurj_reindex_iff`: when a reindexing is essentially
  surjective.
* `Derivation.IsomonodromyGroupoid.map_comp_toGaugeGroupoid`: base change is compatible with the
  comparison.
* `Derivation.IsomonodromyGroupoid.isIsofibration_map_iff`: base change is an isofibration exactly
  when isomorphisms of connections in the family lift.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1.
-/

public section

open CategoryTheory TauCeti WithConv

namespace Derivation

variable {R B H X : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing H] [HopfAlgebra R H]

/-- **The isomonodromy groupoid** of a family `c` of connections `D + c x` on the trivial
`G`-torsor over `B`: its objects are the parameters `x : X`, and an arrow `x ⟶ y` is an arrow
`c x ⟶ c y` of the gauge groupoid, that is, a point `g` with `gauge g (c x) = c y`. -/
abbrev IsomonodromyGroupoid (D : Derivation R B B)
    (c : X → Derivation R H (Bialgebra.CounitAlgebra R H B)) : Type _ :=
  InducedCategory (D.GaugeGroupoid H) fun x ↦ GaugeGroupoid.objEquiv D (c x)

namespace IsomonodromyGroupoid

variable {D : Derivation R B B} {c : X → Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- Every arrow of the isomonodromy groupoid is invertible. The instance is stated for a general
coefficient ring because it is not found by unfolding over rings such as `R[ε]⸨X⸩`, where the group
structure on the points is only recognized up to unfolding of the ring structure. -/
instance isGroupoid : IsGroupoid (D.IsomonodromyGroupoid c) :=
  inferInstance

variable (D c) in
/-- The objects of the isomonodromy groupoid are the parameters of the family. -/
def objEquiv : X ≃ D.IsomonodromyGroupoid c := Equiv.refl _

/-- The gauge transformation labelling an arrow of the isomonodromy groupoid. -/
noncomputable def gauge {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) : WithConv (H →ₐ[R] B) :=
  GaugeGroupoid.gauge f.hom

/-- The arrow of the gauge groupoid underlying an arrow of the isomonodromy groupoid has the same
gauge transformation. -/
@[simp]
theorem gauge_hom {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    GaugeGroupoid.gauge f.hom = gauge f :=
  (rfl)

/-- An arrow `a ⟶ b` carries the connection of `a` to that of `b`. -/
@[simp]
theorem pointGauge_gauge {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    D.pointGauge (gauge f) (c ((objEquiv D c).symm a)) = c ((objEquiv D c).symm b) := by
  have h := GaugeGroupoid.pointGauge_gauge f.hom
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

/-- Arrows of the isomonodromy groupoid are determined by their gauge transformations. -/
@[ext]
theorem hom_ext {a b : D.IsomonodromyGroupoid c} {f f' : a ⟶ b} (h : gauge f = gauge f') :
    f = f' :=
  InducedCategory.hom_ext (GaugeGroupoid.hom_ext h)

/-- **The target of an arrow is determined by its source and its gauge transformation**, if
different parameters have different connections. -/
theorem eq_of_gauge_eq (hc : Function.Injective c) {x y y' : X}
    {f : objEquiv D c x ⟶ objEquiv D c y} {f' : objEquiv D c x ⟶ objEquiv D c y'}
    (h : gauge f = gauge f') : y = y' := by
  have hf := pointGauge_gauge f
  rw [h, pointGauge_gauge, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hf
  exact (hc hf).symm

/-- The arrow `x ⟶ y` given by a point `g` with `gauge g (c x) = c y`. -/
noncomputable def homMk {x y : X} (g : WithConv (H →ₐ[R] B)) (hg : D.pointGauge g (c x) = c y) :
    objEquiv D c x ⟶ objEquiv D c y :=
  InducedCategory.homMk (GaugeGroupoid.homMk g hg)

@[simp]
theorem gauge_homMk {x y : X} (g : WithConv (H →ₐ[R] B)) (hg : D.pointGauge g (c x) = c y) :
    gauge (homMk g hg) = g :=
  GaugeGroupoid.gauge_homMk g hg

/-- **The arrows of the isomonodromy groupoid** from `x` to `y` are the points carrying the
connection `c x` to `c y`. -/
noncomputable def homEquiv {x y : X} :
    (objEquiv D c x ⟶ objEquiv D c y) ≃ {g : WithConv (H →ₐ[R] B) // D.pointGauge g (c x) = c y} :=
  InducedCategory.homEquiv.trans GaugeGroupoid.homEquiv

@[simp]
theorem coe_homEquiv_apply {x y : X} (f : objEquiv D c x ⟶ objEquiv D c y) :
    (homEquiv f : WithConv (H →ₐ[R] B)) = gauge f :=
  GaugeGroupoid.coe_homEquiv_apply f.hom

@[simp]
theorem homEquiv_symm_apply {x y : X}
    (g : {g : WithConv (H →ₐ[R] B) // D.pointGauge g (c x) = c y}) :
    homEquiv.symm g = homMk g.val g.property :=
  homEquiv.symm_apply_eq.mpr <| Subtype.ext <| by rw [coe_homEquiv_apply, gauge_homMk]

/-- The identity arrow is the identity gauge transformation. -/
@[simp]
theorem gauge_id (a : D.IsomonodromyGroupoid c) : gauge (𝟙 a) = 1 :=
  GaugeGroupoid.gauge_id _

/-- The composite of `g : x ⟶ y` followed by `h : y ⟶ z` is the gauge transformation `h * g`. -/
@[simp]
theorem gauge_comp {a b d : D.IsomonodromyGroupoid c} (f : a ⟶ b) (f' : b ⟶ d) :
    gauge (f ≫ f') = gauge f' * gauge f :=
  GaugeGroupoid.gauge_comp f.hom f'.hom

/-- An identity arrow written as `eqToHom` is labelled by the identity gauge transformation. -/
@[simp]
theorem gauge_eqToHom {a b : D.IsomonodromyGroupoid c} (h : a = b) : gauge (eqToHom h) = 1 := by
  subst h
  exact gauge_id a

/-- The inverse of an arrow is labelled by the inverse gauge transformation. -/
@[simp]
theorem gauge_inv {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    gauge (inv f) = (gauge f)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← gauge_comp, IsIso.hom_inv_id, gauge_id]

/-- Two functors to the isomonodromy groupoid are equal when they agree on objects and on the gauge
transformations labelling the images of arrows. -/
theorem functor_ext {E : Type*} [Category* E] {F G : E ⥤ D.IsomonodromyGroupoid c}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b : E} (f : a ⟶ b), gauge (F.map f) = gauge (G.map f)) : F = G :=
  CategoryTheory.Functor.ext hobj fun _ _ f ↦ hom_ext <| by
    rw [gauge_comp, gauge_comp, gauge_eqToHom, gauge_eqToHom, one_mul, mul_one, hmap]

/-- Two parameters are isomorphic exactly when their connections are gauge equivalent. -/
theorem isIsomorphic_objEquiv_iff {x y : X} :
    IsIsomorphic (objEquiv D c x) (objEquiv D c y) ↔
      ∃ g : WithConv (H →ₐ[R] B), D.pointGauge g (c x) = c y :=
  Groupoid.isIsomorphic_iff_nonempty_hom.trans <|
    homEquiv.nonempty_congr.trans nonempty_subtype

/-! ### Gauge transformations in a subgroup -/

section GaugeMem

/-- The property of an arrow of the isomonodromy groupoid that its gauge transformation belongs to
the subgroup `S` of `G(B)`. -/
def gaugeMem (S : Subgroup (WithConv (H →ₐ[R] B))) : MorphismProperty (D.IsomonodromyGroupoid c) :=
  fun _ _ f ↦ gauge f ∈ S

variable {S : Subgroup (WithConv (H →ₐ[R] B))}

/-- The defining property of the arrows with gauge transformation in `S`. -/
@[simp]
theorem gaugeMem_iff {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    gaugeMem S f ↔ gauge f ∈ S :=
  Iff.rfl

/-- Identities have their gauge transformation in `S`, and so have composites of arrows which
do. -/
instance : (gaugeMem (D := D) (c := c) S).IsMultiplicative where
  id_mem _ := by rw [gaugeMem_iff, gauge_id]; exact one_mem _
  comp_mem _ _ hf hg := by
    rw [gaugeMem_iff, gauge_comp]
    exact mul_mem hg hf

/-- If an arrow has its gauge transformation in `S`, so has its inverse. -/
theorem stableUnderInverse_gaugeMem :
    (gaugeMem (D := D) (c := c) S).StableUnderInverse := fun _ _ f hf ↦ by
  rw [gaugeMem_iff, ← IsIso.Iso.inv_hom, gauge_inv]
  exact inv_mem hf

instance : IsGroupoid (WideSubcategory (gaugeMem (D := D) (c := c) S)) :=
  MorphismProperty.StableUnderInverse.isGroupoid_wideSubcategory stableUnderInverse_gaugeMem

/-- **The wide subgroupoid** of the arrows with gauge transformation in `S`. -/
noncomputable instance : Groupoid (WideSubcategory (gaugeMem (D := D) (c := c) S)) :=
  .ofIsGroupoid

end GaugeMem

/-! ### The comparison with the gauge groupoid -/

variable (D c) in
/-- **The comparison functor** from the isomonodromy groupoid to the gauge groupoid: it sends a
parameter `x` to the connection `D + c x` and does not change the gauge transformations. -/
noncomputable def toGaugeGroupoid : D.IsomonodromyGroupoid c ⥤ D.GaugeGroupoid H :=
  inducedFunctor _

@[simp]
theorem toGaugeGroupoid_obj_objEquiv (x : X) :
    (toGaugeGroupoid D c).obj (objEquiv D c x) = GaugeGroupoid.objEquiv D (c x) :=
  (rfl)

@[simp]
theorem objEquiv_symm_toGaugeGroupoid_obj (a : D.IsomonodromyGroupoid c) :
    (GaugeGroupoid.objEquiv D).symm ((toGaugeGroupoid D c).obj a) =
      c ((objEquiv D c).symm a) := by
  obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
  simp

@[simp]
theorem gauge_toGaugeGroupoid_map {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    GaugeGroupoid.gauge ((toGaugeGroupoid D c).map f) = gauge f :=
  (rfl)

variable (D c) in
/-- The comparison functor is fully faithful: the arrows of the isomonodromy groupoid are all
isomorphisms of the underlying connections. -/
noncomputable def fullyFaithfulToGaugeGroupoid : (toGaugeGroupoid D c).FullyFaithful :=
  fullyFaithfulInducedFunctor _

instance : (toGaugeGroupoid D c).Full := (fullyFaithfulToGaugeGroupoid D c).full

instance : (toGaugeGroupoid D c).Faithful := (fullyFaithfulToGaugeGroupoid D c).faithful

/-- The comparison functor is essentially surjective, and so an equivalence, exactly when every
connection is a gauge transform of a member of the family. -/
theorem essSurj_toGaugeGroupoid_iff :
    (toGaugeGroupoid D c).EssSurj ↔
      ∀ A : Derivation R H (Bialgebra.CounitAlgebra R H B),
        ∃ (x : X) (g : WithConv (H →ₐ[R] B)), D.pointGauge g (c x) = A := by
  refine ⟨fun h A ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := h.mem_essImage (GaugeGroupoid.objEquiv D A)
    obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
    exact ⟨x, GaugeGroupoid.isIsomorphic_objEquiv_iff.mp ⟨e⟩⟩
  · obtain ⟨A, rfl⟩ := (GaugeGroupoid.objEquiv D).surjective a
    obtain ⟨x, hx⟩ := h A
    exact ⟨objEquiv D c x, GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr hx⟩

/-! ### Quasi-inverses of the comparison functor -/

section OfGaugeGroupoid

variable (u : Derivation R H (Bialgebra.CounitAlgebra R H B) → X)
  (g : Derivation R H (Bialgebra.CounitAlgebra R H B) → WithConv (H →ₐ[R] B))
  (hg : ∀ A, D.pointGauge (g A) (c (u A)) = A)

/-- **The quasi-inverse given by a choice of parameters**: a choice, for every connection `A`, of a
parameter `u A` and a point `g A` carrying `c (u A)` to `A` gives a functor from the gauge groupoid
to the isomonodromy groupoid. It sends `A` to `u A`, and it conjugates gauge transformations by the
points `g A`. -/
noncomputable def ofGaugeGroupoid : D.GaugeGroupoid H ⥤ D.IsomonodromyGroupoid c where
  obj a := objEquiv D c (u ((GaugeGroupoid.objEquiv D).symm a))
  map {a b} f := homMk
    ((g ((GaugeGroupoid.objEquiv D).symm b))⁻¹ * GaugeGroupoid.gauge f *
      g ((GaugeGroupoid.objEquiv D).symm a)) <| by
    rw [pointGauge_mul, pointGauge_mul, hg, GaugeGroupoid.pointGauge_gauge]
    nth_rw 2 [← hg ((GaugeGroupoid.objEquiv D).symm b)]
    exact D.pointGauge_inv_pointGauge _ _
  map_id _ := hom_ext (by simp)
  map_comp _ _ := hom_ext (by simp [mul_assoc])

@[simp]
theorem ofGaugeGroupoid_obj_objEquiv (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (ofGaugeGroupoid u g hg).obj (GaugeGroupoid.objEquiv D A) = objEquiv D c (u A) :=
  congrArg (fun A ↦ objEquiv D c (u A)) ((GaugeGroupoid.objEquiv D).symm_apply_apply A)

@[simp]
theorem gauge_ofGaugeGroupoid_map {a b : D.GaugeGroupoid H} (f : a ⟶ b) :
    gauge ((ofGaugeGroupoid u g hg).map f) =
      (g ((GaugeGroupoid.objEquiv D).symm b))⁻¹ * GaugeGroupoid.gauge f *
        g ((GaugeGroupoid.objEquiv D).symm a) :=
  gauge_homMk _ _

/-- The chosen point `g A`, as an arrow from the connection of the image of `a` to `a`. -/
private noncomputable def ofGaugeGroupoidCompHom (a : D.GaugeGroupoid H) :
    (toGaugeGroupoid D c).obj ((ofGaugeGroupoid u g hg).obj a) ⟶ a :=
  GaugeGroupoid.homMk (g ((GaugeGroupoid.objEquiv D).symm a)) (hg _) ≫
    eqToHom ((GaugeGroupoid.objEquiv D).apply_symm_apply a)

private theorem gauge_ofGaugeGroupoidCompHom (a : D.GaugeGroupoid H) :
    GaugeGroupoid.gauge (ofGaugeGroupoidCompHom u g hg a) =
      g ((GaugeGroupoid.objEquiv D).symm a) :=
  (GaugeGroupoid.gauge_comp _ _).trans <|
    (congrArg₂ (· * ·) (GaugeGroupoid.gauge_eqToHom _) (GaugeGroupoid.gauge_homMk _ _)).trans
      (one_mul _)

/-- The functor given by a choice of parameters is a quasi-inverse of the comparison functor: at a
connection `A` the isomorphism is the chosen point `g A`. -/
noncomputable def ofGaugeGroupoidCompIso :
    ofGaugeGroupoid u g hg ⋙ toGaugeGroupoid D c ≅ 𝟭 (D.GaugeGroupoid H) :=
  NatIso.ofComponents (fun a ↦ asIso (ofGaugeGroupoidCompHom u g hg a)) fun f ↦
    GaugeGroupoid.hom_ext (by simp [gauge_ofGaugeGroupoidCompHom, mul_assoc])

@[simp]
theorem gauge_ofGaugeGroupoidCompIso_hom_app (a : D.GaugeGroupoid H) :
    GaugeGroupoid.gauge ((ofGaugeGroupoidCompIso u g hg).hom.app a) =
      g ((GaugeGroupoid.objEquiv D).symm a) :=
  gauge_ofGaugeGroupoidCompHom u g hg a

@[simp]
theorem gauge_ofGaugeGroupoidCompIso_inv_app (a : D.GaugeGroupoid H) :
    GaugeGroupoid.gauge ((ofGaugeGroupoidCompIso u g hg).inv.app a) =
      (g ((GaugeGroupoid.objEquiv D).symm a))⁻¹ := by
  rw [← gauge_ofGaugeGroupoidCompIso_hom_app u g hg a, ← GaugeGroupoid.gauge_inv,
    NatIso.inv_hom_app]

end OfGaugeGroupoid

variable (D c) in
/-- **The automorphisms of a parameter** `x` in the isomonodromy groupoid are the gauge stabilizer
of its connection `D + c x`. -/
noncomputable def stabilizerMulEquivAut (x : X) :
    D.pointGaugeStabilizer (c x) ≃* Aut (objEquiv D c x) :=
  (GaugeGroupoid.stabilizerMulEquivAut D (c x)).trans
    ((fullyFaithfulToGaugeGroupoid D c).autMulEquivOfFullyFaithful (objEquiv D c x)).symm

@[simp]
theorem gauge_stabilizerMulEquivAut_hom (x : X) (g : D.pointGaugeStabilizer (c x)) :
    gauge (stabilizerMulEquivAut D c x g).asIso.hom = g :=
  GaugeGroupoid.gauge_stabilizerMulEquivAut_hom (c x) g

@[simp]
theorem coe_stabilizerMulEquivAut_symm_apply (x : X) (e : Aut (objEquiv D c x)) :
    ((stabilizerMulEquivAut D c x).symm e : WithConv (H →ₐ[R] B)) = gauge e.asIso.hom := by
  obtain ⟨g, rfl⟩ := (stabilizerMulEquivAut D c x).surjective e
  rw [MulEquiv.symm_apply_apply, gauge_stabilizerMulEquivAut_hom]

/-! ### Base change -/

section Map

variable {C E Y Z : Type*} [CommRing C] [Algebra R C] [CommRing E] [Algebra R E]
  {c' : Y → Derivation R H (Bialgebra.CounitAlgebra R H C)}
  {c'' : Z → Derivation R H (Bialgebra.CounitAlgebra R H E)}
  (φ : B →ₐ[R] C) {D' : Derivation R C C} (hφ : ∀ b, D' (φ b) = φ (D b))
  (u : X → Y) (hu : ∀ x, mapValue φ (c x) = c' (u x))

/-- **Base change of the isomonodromy groupoid** along an algebra map `φ : B → C` intertwining the
derivations `D` and `D'`, and a map `u` of parameters with `φ ∘ c x = c' (u x)`: it sends `x` to
`u x` and the gauge transformation `g` to `φ ∘ g`. -/
noncomputable def map : D.IsomonodromyGroupoid c ⥤ D'.IsomonodromyGroupoid c' where
  obj a := objEquiv D' c' (u ((objEquiv D c).symm a))
  map f := homMk (AlgHom.mapValue φ (gauge f)) <| by
    rw [← hu, ← mapValue_pointGauge D φ D' hφ, pointGauge_gauge, hu]
  map_id _ := hom_ext (by rw [gauge_homMk, gauge_id, map_one, gauge_id])
  map_comp _ _ := hom_ext (by simp only [gauge_homMk, gauge_comp, map_mul])

@[simp]
theorem map_obj_objEquiv (x : X) :
    (map φ hφ u hu).obj (objEquiv D c x) = objEquiv D' c' (u x) :=
  (rfl)

@[simp]
theorem objEquiv_symm_map_obj (a : D.IsomonodromyGroupoid c) :
    (objEquiv D' c').symm ((map φ hφ u hu).obj a) = u ((objEquiv D c).symm a) := by
  obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
  simp

/-- Base change sends the gauge transformation `g` to `φ ∘ g`. -/
@[simp]
theorem gauge_map {a b : D.IsomonodromyGroupoid c} (f : a ⟶ b) :
    gauge ((map φ hφ u hu).map f) = AlgHom.mapValue φ (gauge f) :=
  gauge_homMk _ _

/-- Base changes along equal algebra maps and equal maps of parameters are equal. -/
theorem map_congr {φ' : B →ₐ[R] C} {u' : X → Y} (h : φ = φ') (h' : u = u') :
    map φ hφ u hu = map φ' (h ▸ hφ) u' (h ▸ h' ▸ hu) := by
  subst h h'
  rfl

/-- Base change of the isomonodromy groupoid lies over base change of the gauge groupoid. -/
theorem map_comp_toGaugeGroupoid :
    map φ hφ u hu ⋙ toGaugeGroupoid D' c' = toGaugeGroupoid D c ⋙ GaugeGroupoid.map φ D' hφ := by
  refine GaugeGroupoid.functor_ext (fun a ↦ ?_) fun f ↦ by simp
  obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
  simp [hu]

/-- Base change along an injective algebra map is faithful. -/
theorem faithful_map (hφinj : Function.Injective φ) : (map φ hφ u hu).Faithful where
  map_injective h := hom_ext <| AlgHom.mapValue_injective hφinj <| by
    simpa using congrArg gauge h

/-- Base change of the isomonodromy groupoid of any family of connections is full when base change
of the gauge groupoid is. -/
theorem full_map [(GaugeGroupoid.map (H := H) φ D' hφ).Full] : (map φ hφ u hu).Full :=
  .of_comp_faithful_iso (eqToIso (map_comp_toGaugeGroupoid φ hφ u hu))

/-- **When isomorphisms of connections lift along a base change.** Base change along `φ` is an
isofibration exactly when every isomorphism `g : φ ∘ c x → c' y` over `C` lifts to an isomorphism
from `c x` to some member `c x'` of the family over `B` with `u x' = y`. -/
theorem isIsofibration_map_iff :
    (map φ hφ u hu).IsIsofibration ↔
      ∀ (x : X) (y : Y) (g : WithConv (H →ₐ[R] C)), D'.pointGauge g (mapValue φ (c x)) = c' y →
        ∃ (x' : X) (g' : WithConv (H →ₐ[R] B)),
          D.pointGauge g' (c x) = c x' ∧ u x' = y ∧ AlgHom.mapValue φ g' = g := by
  refine (Functor.IsIsofibration.iff_exists_iso_lift_dom _).trans ⟨fun h x y g hg ↦ ?_,
    fun h a b i ↦ ?_⟩
  · -- The base change of the object of `x` is the object of `u x` by `map_obj_objEquiv`.
    let e : (map φ hφ u hu).obj (objEquiv D c x) ⟶ objEquiv D' c' y := homMk g (hu x ▸ hg)
    have he : gauge e = g := gauge_homMk g _
    obtain ⟨a, i, hi⟩ := h (objEquiv D c x) (objEquiv D' c' y) (asIso e)
    obtain ⟨x', rfl⟩ := (objEquiv D c).surjective a
    refine ⟨x', gauge i.hom, by simpa using pointGauge_gauge i.hom, ?_, ?_⟩
    · exact (objEquiv D' c').injective
        ((map_obj_objEquiv ..).symm.trans
          (IsHomLift.codomain_eq (map φ hφ u hu) (asIso e).hom i.hom))
    · rw [← gauge_map φ hφ u hu, IsHomLift.fac' (map φ hφ u hu) (asIso e).hom i.hom, gauge_comp,
        gauge_comp, gauge_eqToHom, gauge_eqToHom, one_mul, mul_one, asIso_hom, he]
  · obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
    obtain ⟨y, rfl⟩ := (objEquiv D' c').surjective b
    obtain ⟨x', g, hg, rfl, hgi⟩ := h x y (gauge i.hom) (by
      simpa [hu] using pointGauge_gauge i.hom)
    refine ⟨objEquiv D c x', asIso (homMk g hg), ?_⟩
    refine IsHomLift.of_fac' _ _ _ rfl (map_obj_objEquiv ..) (hom_ext ?_)
    rw [gauge_comp, gauge_comp, gauge_eqToHom, gauge_eqToHom, one_mul, mul_one, asIso_hom,
      gauge_map, gauge_homMk, hgi]

variable (D c) in
/-- Base change along the identity is the identity functor. -/
theorem map_id :
    map (AlgHom.id R B) (D := D) (D' := D) (fun b ↦ by rw [AlgHom.id_apply, AlgHom.id_apply]) id
        (fun x ↦ by rw [mapValue_id, LinearMap.id_apply, id]) =
      𝟭 (D.IsomonodromyGroupoid c) :=
  functor_ext (fun a ↦ by obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a; simp) fun f ↦
    (gauge_map _ _ _ _ f).trans (by simp)

/-- Base change is compatible with composition of algebra maps. -/
theorem map_comp (ψ : C →ₐ[R] E) {D'' : Derivation R E E} (hψ : ∀ b, D'' (ψ b) = ψ (D' b))
    (v : Y → Z) (hv : ∀ y, mapValue ψ (c' y) = c'' (v y)) :
    map φ hφ u hu ⋙ map ψ hψ v hv =
      map (ψ.comp φ) (fun b ↦ by rw [AlgHom.comp_apply, hψ, hφ, AlgHom.comp_apply]) (v ∘ u)
        (fun x ↦ by rw [mapValue_comp, LinearMap.comp_apply, hu, hv, Function.comp_apply]) :=
  functor_ext (fun a ↦ by obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a; simp) fun f ↦ by
    simp [AlgHom.mapValue_apply, AlgHom.comp_assoc]

end Map

/-! ### Change of parameters -/

section Reindex

variable {Y : Type*} {c' : Y → Derivation R H (Bialgebra.CounitAlgebra R H B)}
  (u : Y → X) (hu : ∀ y, c (u y) = c' y)

variable (D) in
/-- **Change of parameters**: if `c' y = c (u y)` for a map `u : Y → X` of parameters, then `u`
induces a functor from the isomonodromy groupoid of the family `c'` to that of `c`, the identity on
gauge transformations. It is base change along the identity of `B`. -/
noncomputable def reindex : D.IsomonodromyGroupoid c' ⥤ D.IsomonodromyGroupoid c :=
  map (AlgHom.id R B) (fun b ↦ by rw [AlgHom.id_apply, AlgHom.id_apply]) u fun y ↦ by
    rw [mapValue_id, LinearMap.id_apply, hu]

@[simp]
theorem reindex_obj_objEquiv (y : Y) :
    (reindex D u hu).obj (objEquiv D c' y) = objEquiv D c (u y) :=
  map_obj_objEquiv _ _ _ _ y

@[simp]
theorem objEquiv_symm_reindex_obj (a : D.IsomonodromyGroupoid c') :
    (objEquiv D c).symm ((reindex D u hu).obj a) = u ((objEquiv D c').symm a) :=
  objEquiv_symm_map_obj _ _ _ _ a

@[simp]
theorem gauge_reindex_map {a b : D.IsomonodromyGroupoid c'} (f : a ⟶ b) :
    gauge ((reindex D u hu).map f) = gauge f :=
  (gauge_map _ _ _ _ f).trans (by simp)

variable (D) in
/-- A change of parameters is fully faithful. -/
noncomputable def fullyFaithfulReindex : (reindex D u hu).FullyFaithful where
  preimage {a b} f := homMk (x := (objEquiv D c').symm a) (y := (objEquiv D c').symm b) (gauge f)
    (by simpa only [objEquiv_symm_reindex_obj, hu] using pointGauge_gauge f)
  map_preimage _ := hom_ext ((gauge_reindex_map _ _ _).trans (gauge_homMk _ _))
  preimage_map _ := hom_ext ((gauge_homMk _ _).trans (gauge_reindex_map _ _ _))

instance : (reindex D u hu).Full := (fullyFaithfulReindex D u hu).full

instance : (reindex D u hu).Faithful := (fullyFaithfulReindex D u hu).faithful

/-- A change of parameters `u` is essentially surjective, and so an equivalence, exactly when every
connection of the family `c` is a gauge transform of one with a parameter in the range of `u`. -/
theorem essSurj_reindex_iff :
    (reindex D u hu).EssSurj ↔
      ∀ x, ∃ (y : Y) (g : WithConv (H →ₐ[R] B)), D.pointGauge g (c (u y)) = c x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := h.mem_essImage (objEquiv D c x)
    obtain ⟨y, rfl⟩ := (objEquiv D c').surjective a
    exact ⟨y, isIsomorphic_objEquiv_iff.mp ⟨e⟩⟩
  · obtain ⟨x, rfl⟩ := (objEquiv D c).surjective a
    obtain ⟨y, hy⟩ := h x
    exact ⟨objEquiv D c' y, isIsomorphic_objEquiv_iff.mpr hy⟩

/-- A change of parameters does not change the underlying connections. -/
theorem reindex_comp_toGaugeGroupoid :
    reindex D u hu ⋙ toGaugeGroupoid D c = toGaugeGroupoid D c' :=
  (map_comp_toGaugeGroupoid _ _ _ _).trans (by rw [GaugeGroupoid.map_id, Functor.comp_id])

end Reindex

end IsomonodromyGroupoid

end Derivation
