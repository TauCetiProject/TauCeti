/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Bilinear
public import TauCeti.CategoryTheory.Sites.Canonical

/-!
# Strongly alternating pairings

Let `C` be a cartesian monoidal category with a Grothendieck topology `J`, and let `A` and `M`
be group objects of `C`. For group schemes over a base `S`, `C` is `Over S`, `J` is a topology
such as the fpqc or fppf topology, and `M` is the multiplicative group `𝔾_m`.

Let `A` be commutative. A central extension of sheaves of groups `1 → M → E → A → 1` then determines
a pairing on `A`: for two local sections `x`, `y` of `A`, choose lifts `u`, `v` to `E`; since `x`
and `y` commute, the commutator `u * v * u⁻¹ * v⁻¹` lies in `M` and does not depend on the lifts. A
morphism `e : A ⊗ A ⟶ M` is *strongly alternating* (`TauCeti.CategoryTheory.IsStronglyAlternating`)
if, locally on the base, it is the commutator pairing of such an extension. This is the property
enjoyed by the commutator pairing of a theta group. When `J` is subcanonical, it implies the
identity `e(x, x) = 1` on all points (`TauCeti.CategoryTheory.IsAlternating`), which in turn implies
skew symmetry for bilinear `e` (`TauCeti.CategoryTheory.IsAlternating.isSkewSymmetric`).

Over an object `U` of `C`, the base change of `A` to `C/U` has the same points as `A`: a point of
it over `V → U` is a morphism `V ⟶ A`. So an extension over `U`
(`TauCeti.CategoryTheory.CommutatorExtension`) is a sheaf of groups `E` on `C/U` for the induced
topology `J.over U`, with morphisms `inl : M ⟶ E` and `rightHom : E ⟶ A` of presheaves of groups
on `C/U` (evaluated at `V → U`, they are maps between `V ⟶ M`, `E(V)` and `V ⟶ A`), such that
`inl` is injective with central image equal to the kernel of `rightHom`, `rightHom` is locally
surjective, and the commutator `⁅u, v⁆ = u * v * u⁻¹ * v⁻¹` of any two sections `u`, `v` of `E`
is `inl (e (rightHom u, rightHom v))`. The field names follow Mathlib's `GroupExtension`.

The commutator pairing of an extension over `U` is alternating and bilinear on points over `U`:
identities between points of `M` can be checked locally, on lifts to `E`, because `E` is a sheaf
and `inl` is injective. Consequently a strongly alternating morphism is bilinear and alternating
(`TauCeti.CategoryTheory.IsStronglyAlternating.isBilinear` and
`TauCeti.CategoryTheory.IsStronglyAlternating.isAlternating`), hence skew-symmetric
(`TauCeti.CategoryTheory.IsStronglyAlternating.isSkewSymmetric`), provided `J` is subcanonical, so
that morphisms into `M` can be compared locally on the base. Alternation holds because a lift of
`x` commutes with itself; bilinearity follows from the commutator identities
`⁅u * u', v⁆ = u * ⁅u', v⁆ * u⁻¹ * ⁅u, v⁆` and `⁅u, v * v'⁆ = ⁅u, v⁆ * v * ⁅u, v'⁆ * v⁻¹`, whose
conjugated factors are central.

Strong alternation is stable under two operations on the pairing, each carried by an operation on
the local extensions. For a homomorphism `f : B ⟶ A` from a commutative group object, the fibre
product of the points of `B` with an extension `E` of `A` over the points of `A` is an extension of
`B` whose commutator pairing is the restriction `(f ⊗ₘ f) ≫ e`
(`TauCeti.CategoryTheory.CommutatorExtension.pullback`), for a subcanonical topology `J`: the
fibre product is a sheaf because the points of `A` and `B` are sheaves. Commutativity of `B` is
needed: the commutator of two lifts of points of `B` lies in `M` only if the points themselves
commute. Along an isomorphism `φ : M' ≅ M` of group objects, relabelling the inclusion of `M`
keeps the middle term and the projection and turns the commutator pairing into `e ≫ φ⁻¹`
(`TauCeti.CategoryTheory.CommutatorExtension.relabelKer`). For commutative `M` and `φ` the
inversion of `M`, this is the pushout along `m ↦ m⁻¹`, which inverts the commutator pairing
(`TauCeti.CategoryTheory.CommutatorExtension.inv`).

These two constructions follow Tau Ceti's constructions for extensions of abstract groups:
`GroupExtension.pullbackSubgroup` and `GroupExtension.pullback` in
`TauCeti.GroupTheory.GroupExtension.Pullback`, and `GroupExtension.relabelKer` in
`TauCeti.GroupTheory.GroupExtension.Basic`, with the same names, the same `(b, u)` ordering of
fibre-product pairs and the same direction `M' ≅ M` of the kernel isomorphism. Those declarations
do not apply directly, because the projection of a `CommutatorExtension` is only locally
surjective.

## Main definitions

* `TauCeti.CategoryTheory.CommutatorExtension J e U`: a central extension of `A` by `M` over
  `U`, as a sheaf of groups on `C/U`, whose commutator pairing is `e`.
* `TauCeti.CategoryTheory.IsStronglyAlternating J e`: such extensions exist over the members of
  a family covering the terminal object.
* `TauCeti.CategoryTheory.CommutatorExtension.pullback`: for subcanonical `J`, the pullback of an
  extension of `A` along a homomorphism `f : B ⟶ A` from a commutative group object, an extension
  of `B` with commutator pairing `(f ⊗ₘ f) ≫ e`.
* `TauCeti.CategoryTheory.CommutatorExtension.relabelKer`: the extension of `A` by `M'` obtained
  along an isomorphism `φ : M' ≅ M`, with commutator pairing `e ≫ φ⁻¹`.
* `TauCeti.CategoryTheory.CommutatorExtension.inv`: the pushout of an extension along the
  inversion of a commutative `M`, with commutator pairing `e⁻¹`.

## Main results

* `TauCeti.CategoryTheory.CommutatorExtension.lift_self_comp_eq_one`,
  `TauCeti.CategoryTheory.CommutatorExtension.lift_mul_left_comp` and
  `TauCeti.CategoryTheory.CommutatorExtension.lift_mul_right_comp`: the commutator pairing of an
  extension over `U` is alternating and bilinear on points over `U`.
* `TauCeti.CategoryTheory.CommutatorExtension.isStronglyAlternating`: an extension over the
  terminal object makes `e` strongly alternating.
* `TauCeti.CategoryTheory.IsStronglyAlternating.isAlternating`,
  `TauCeti.CategoryTheory.IsStronglyAlternating.isBilinear` and
  `TauCeti.CategoryTheory.IsStronglyAlternating.isSkewSymmetric`: for subcanonical `J`, a
  strongly alternating morphism is alternating, bilinear and skew-symmetric.
* `TauCeti.CategoryTheory.IsStronglyAlternating.tensorHom_comp`: the restriction of a strongly
  alternating morphism along a homomorphism from a commutative group object is strongly
  alternating, for a subcanonical topology.
* `TauCeti.CategoryTheory.IsStronglyAlternating.comp_iso` and
  `TauCeti.CategoryTheory.IsStronglyAlternating.inv`: composing a strongly alternating morphism
  with an isomorphism of group objects, or inverting it when `M` is commutative, gives a strongly
  alternating morphism.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645v1, Remark 10.3.2 and (10.3.3).
* G. Faltings, C.-L. Chai, *Degeneration of abelian varieties*, the introduction to Chapter I.5.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped MonObj commutatorElement

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (J : GrothendieckTopology C) {A M : C} [GrpObj A] [GrpObj M]

/-- A central extension `1 → M → E → A → 1` over `U` whose commutator pairing is
`e : A ⊗ A ⟶ M`. Here `E` is a sheaf of groups on `C/U` for the topology `J.over U`, and `A`
and `M` enter through their points: over `V → U`, `inl` maps `V ⟶ M` to `E(V)` and `rightHom`
maps `E(V)` to `V ⟶ A`. The map `inl` is injective with central image equal to the kernel of
`rightHom`, the map `rightHom` is locally surjective, and the commutator
`⁅u, v⁆ = u * v * u⁻¹ * v⁻¹` is `inl (e (rightHom u, rightHom v))` for all sections `u`, `v` of
`E`. -/
structure CommutatorExtension (e : A ⊗ A ⟶ M) (U : C) where
  /-- The middle term `E` of the extension, a presheaf of groups on `C/U`. -/
  middle : (Over U)ᵒᵖ ⥤ GrpCat.{v}
  /-- The middle term is a sheaf for the induced topology `J.over U`. -/
  isSheaf : Presheaf.IsSheaf (J.over U) middle
  /-- The inclusion of `M`, on points over `U`. -/
  inl : (Over.forget U).op ⋙ yonedaGrpObj M ⟶ middle
  /-- The projection to `A`, on points over `U`. -/
  rightHom : middle ⟶ (Over.forget U).op ⋙ yonedaGrpObj A
  /-- The inclusion of `M` is injective. -/
  inl_injective (V : (Over U)ᵒᵖ) : Function.Injective (inl.app V).hom
  /-- The image of `M` is the kernel of the projection. -/
  range_inl_eq_ker_rightHom (V : (Over U)ᵒᵖ) : (inl.app V).hom.range = (rightHom.app V).hom.ker
  /-- The image of `M` is central. -/
  commute_inl (V : (Over U)ᵒᵖ) (m : V.unop.left ⟶ M) (u : middle.obj V) :
    Commute ((inl.app V).hom m) u
  /-- The projection is locally surjective: points of `A` lift locally. -/
  isLocallySurjective_rightHom : Presheaf.IsLocallySurjective (J.over U) rightHom
  /-- The commutator of two sections is the value of `e` on their images. -/
  commutatorElement_eq (V : (Over U)ᵒᵖ) (u v : middle.obj V) :
    ⁅u, v⁆ = (inl.app V).hom (lift ((rightHom.app V).hom u) ((rightHom.app V).hom v) ≫ e)

/-- A morphism `e : A ⊗ A ⟶ M` is *strongly alternating* for the topology `J` if, locally on the
base, it is the commutator pairing of a central extension of `A` by `M`: there is a family of
morphisms `U ⟶ 𝟙_ C` generating a covering sieve of the terminal object, with a
`CommutatorExtension J e U` over each member. -/
def IsStronglyAlternating (e : A ⊗ A ⟶ M) : Prop :=
  ∃ R : Presieve (𝟙_ C), Sieve.generate R ∈ J (𝟙_ C) ∧
    ∀ ⦃U : C⦄ (f : U ⟶ 𝟙_ C), R f → Nonempty (CommutatorExtension J e U)

/-- Unfolding `IsStronglyAlternating`: `e` is strongly alternating if and only if some family of
morphisms `U ⟶ 𝟙_ C` generating a covering sieve carries a `CommutatorExtension J e U` over each
member. -/
theorem isStronglyAlternating_def {e : A ⊗ A ⟶ M} :
    IsStronglyAlternating J e ↔ ∃ R : Presieve (𝟙_ C), Sieve.generate R ∈ J (𝟙_ C) ∧
      ∀ ⦃U : C⦄ (f : U ⟶ 𝟙_ C), R f → Nonempty (CommutatorExtension J e U) :=
  Iff.rfl

variable {J}

namespace CommutatorExtension

variable {e : A ⊗ A ⟶ M} {U : C} (W : CommutatorExtension J e U)

/-- Every point `x` of `A` over `V` lifts to the extension locally: its image sieve, of the
morphisms to `V` along which `x` lifts, is covering. -/
private lemma imageSieve_mem {V : Over U} (x : V.left ⟶ A) :
    Presheaf.imageSieve W.rightHom x ∈ J.over U V :=
  have := W.isLocallySurjective_rightHom
  Presheaf.imageSieve_mem (J.over U) W.rightHom (U := op V) x

/-- Restricting a point `x : V.left ⟶ X` of a group object `X` along `g : V' ⟶ V` in `C/U`
precomposes it with `g.left`. This holds by `rfl`: `yonedaGrpObj X` sends a morphism to
precomposition by it, wrapped in `GrpCat.ofHom`, and `Over.forget U` sends `g` to `g.left`. -/
private lemma map_yonedaGrpObj_apply {X : C} [GrpObj X] {V V' : Over U} (g : V' ⟶ V)
    (x : V.left ⟶ X) : (((Over.forget U).op ⋙ yonedaGrpObj X).map g.op).hom x = g.left ≫ x :=
  (rfl)

/-- A member `g : V' ⟶ V` of the image sieve of a point `x` of `A` over `V` gives a section of
the extension over `V'` lifting `g.left ≫ x`. -/
private lemma exists_rightHom_eq {V V' : Over U} {x : V.left ⟶ A} {g : V' ⟶ V}
    (hg : Presheaf.imageSieve W.rightHom x g) :
    ∃ u : W.middle.obj (op V'), (W.rightHom.app _).hom u = g.left ≫ x := by
  obtain ⟨u, hu⟩ := hg
  exact ⟨u, hu.trans (map_yonedaGrpObj_apply g x)⟩

/-- The inclusion of `M` sends the unit point to the unit. The statement is the instance of
`map_one` with the unit taken in the group of points `V.left ⟶ M`. -/
private lemma inl_one (V : Over U) : (W.inl.app (op V)).hom (1 : V.left ⟶ M) = 1 :=
  map_one _

/-- The inclusion of `M` is multiplicative on points. The statement is the instance of `map_mul`
with the product taken in the group of points `V.left ⟶ M`. -/
private lemma inl_mul {V : Over U} (m m' : V.left ⟶ M) :
    (W.inl.app (op V)).hom (m * m') = (W.inl.app (op V)).hom m * (W.inl.app (op V)).hom m' :=
  map_mul _ m m'

/-- The projection to `A` sends a product of lifts of `x` and `x'` to the product `x * x'` in the
group of points `V.left ⟶ A`. -/
private lemma rightHom_mul_eq {V : Over U} {u u' : W.middle.obj (op V)} {x x' : V.left ⟶ A}
    (hu : (W.rightHom.app _).hom u = x) (hu' : (W.rightHom.app _).hom u' = x') :
    (W.rightHom.app _).hom (u * u') = x * x' := by
  rw [map_mul, hu, hu']
  -- the product in `(yonedaGrpObj A).obj _` is by definition the product of points `V.left ⟶ A`
  rfl

include W in
/-- Points of `M` over `V` that agree on a covering sieve of `V` are equal: their images in the
sheaf `E` agree locally, and `inl` is injective. -/
private lemma eq_of_forall_left_comp_eq {V : Over U} {m m' : V.left ⟶ M} {S : Sieve V}
    (hS : S ∈ J.over U V) (h : ∀ ⦃V' : Over U⦄ (g : V' ⟶ V), S g → g.left ≫ m = g.left ≫ m') :
    m = m' := by
  apply W.inl_injective (op V)
  refine W.isSheaf.isSeparated _ S hS _ _ fun V' g hg ↦ ?_
  rw [← NatTrans.naturality_apply W.inl g.op m, ← NatTrans.naturality_apply W.inl g.op m',
    map_yonedaGrpObj_apply, map_yonedaGrpObj_apply, h g hg]

include W in
/-- Points `m`, `m'` of `M` over `V` are equal if, for three points `x₁`, `x₂`, `x₃` of `A` over
`V`, they agree after restriction along every `g : V' ⟶ V` along which all three lift to the
extension: such `g` form a covering sieve of `V`. -/
private lemma eq_of_forall_rightHom_eq₃ {V : Over U} {m m' : V.left ⟶ M} (x₁ x₂ x₃ : V.left ⟶ A)
    (h : ∀ ⦃V' : Over U⦄ (g : V' ⟶ V) (u₁ u₂ u₃ : W.middle.obj (op V')),
      (W.rightHom.app _).hom u₁ = g.left ≫ x₁ → (W.rightHom.app _).hom u₂ = g.left ≫ x₂ →
      (W.rightHom.app _).hom u₃ = g.left ≫ x₃ → g.left ≫ m = g.left ≫ m') :
    m = m' := by
  have hS := (J.over U).intersection_covering
    ((J.over U).intersection_covering (W.imageSieve_mem x₁) (W.imageSieve_mem x₂))
    (W.imageSieve_mem x₃)
  refine W.eq_of_forall_left_comp_eq hS fun V' g ⟨⟨hg₁, hg₂⟩, hg₃⟩ ↦ ?_
  obtain ⟨u₁, hu₁⟩ := W.exists_rightHom_eq hg₁
  obtain ⟨u₂, hu₂⟩ := W.exists_rightHom_eq hg₂
  obtain ⟨u₃, hu₃⟩ := W.exists_rightHom_eq hg₃
  exact h g u₁ u₂ u₃ hu₁ hu₂ hu₃

/-- `e` vanishes on the image of a point `x` of `A` over `U` whenever `x` lifts to the
extension. -/
private lemma lift_self_comp_eq_one_of_rightHom_eq {V : Over U} (u : W.middle.obj (op V))
    {x : V.left ⟶ A} (hu : (W.rightHom.app _).hom u = x) : lift x x ≫ e = 1 := by
  apply W.inl_injective (op V)
  rw [W.inl_one, ← hu, ← W.commutatorElement_eq, commutatorElement_self]

include W in
/-- The commutator pairing of an extension over `U` is alternating on points over `U`: a lift
of `x` commutes with itself, so `e(x, x) = 1` locally, hence everywhere. -/
theorem lift_self_comp_eq_one {V : Over U} (x : V.left ⟶ A) :
    lift x x ≫ e = 1 := by
  refine W.eq_of_forall_left_comp_eq (W.imageSieve_mem x) fun V' g hg ↦ ?_
  obtain ⟨u, hu⟩ := W.exists_rightHom_eq hg
  rw [comp_one, comp_lift_assoc, W.lift_self_comp_eq_one_of_rightHom_eq u hu]

/-- `e` is multiplicative in the first variable on points of `A` over `U` that lift to the
extension. -/
private lemma lift_mul_left_comp_of_rightHom_eq {V : Over U} {u u' v : W.middle.obj (op V)}
    {x x' y : V.left ⟶ A} (hu : (W.rightHom.app _).hom u = x)
    (hu' : (W.rightHom.app _).hom u' = x') (hv : (W.rightHom.app _).hom v = y) :
    lift (x * x') y ≫ e = (lift x y ≫ e) * (lift x' y ≫ e) := by
  apply W.inl_injective (op V)
  -- `⁅u * u', v⁆ = u * ⁅u', v⁆ * u⁻¹ * ⁅u, v⁆`, and the central `⁅u', v⁆` commutes with `u`
  have h := commutatorElement_mul_left_eq_conj_mul u u' v
  rw [W.commutatorElement_eq (op V) u' v, (W.commute_inl (op V) _ u).symm.mul_inv_cancel,
    W.commutatorElement_eq (op V) (u * u') v, W.commutatorElement_eq (op V) u v,
    W.rightHom_mul_eq hu hu', hu, hu', hv] at h
  rw [h, W.inl_mul]
  exact (W.commute_inl (op V) _ _).eq

/-- `e` is multiplicative in the second variable on points of `A` over `U` that lift to the
extension. -/
private lemma lift_mul_right_comp_of_rightHom_eq {V : Over U} {u v v' : W.middle.obj (op V)}
    {x y y' : V.left ⟶ A} (hu : (W.rightHom.app _).hom u = x)
    (hv : (W.rightHom.app _).hom v = y) (hv' : (W.rightHom.app _).hom v' = y') :
    lift x (y * y') ≫ e = (lift x y ≫ e) * (lift x y' ≫ e) := by
  apply W.inl_injective (op V)
  -- `⁅u, v * v'⁆ = ⁅u, v⁆ * v * ⁅u, v'⁆ * v⁻¹`, and the central `⁅u, v'⁆` commutes with `v`
  have h := commutatorElement_mul_right_eq_mul_conj u v v'
  rw [mul_assoc _ v, mul_assoc _ (v * _), W.commutatorElement_eq (op V) u v',
    (W.commute_inl (op V) _ v).symm.mul_inv_cancel, W.commutatorElement_eq (op V) u (v * v'),
    W.commutatorElement_eq (op V) u v, W.rightHom_mul_eq hv hv', hu, hv, hv'] at h
  rw [h, W.inl_mul]

include W in
/-- The commutator pairing of an extension over `U` is multiplicative in the first variable on
points over `U`. -/
theorem lift_mul_left_comp {V : Over U} (x x' y : V.left ⟶ A) :
    lift (x * x') y ≫ e = (lift x y ≫ e) * (lift x' y ≫ e) := by
  refine W.eq_of_forall_rightHom_eq₃ x x' y fun V' g u u' v hu hu' hv ↦ ?_
  simp only [comp_lift_assoc, comp_mul]
  exact W.lift_mul_left_comp_of_rightHom_eq hu hu' hv

include W in
/-- The commutator pairing of an extension over `U` is multiplicative in the second variable on
points over `U`. -/
theorem lift_mul_right_comp {V : Over U} (x y y' : V.left ⟶ A) :
    lift x (y * y') ≫ e = (lift x y ≫ e) * (lift x y' ≫ e) := by
  refine W.eq_of_forall_rightHom_eq₃ x y y' fun V' g u v v' hu hv hv' ↦ ?_
  simp only [comp_lift_assoc, comp_mul]
  exact W.lift_mul_right_comp_of_rightHom_eq hu hv hv'

/-- A central extension over the terminal object whose commutator pairing is `e` makes `e`
strongly alternating. -/
theorem isStronglyAlternating (W : CommutatorExtension J e (𝟙_ C)) : IsStronglyAlternating J e :=
  ⟨.singleton (𝟙 _), by simp [J.top_mem], fun _ _ hf ↦ by cases hf; exact ⟨W⟩⟩

/-! ### Pulling back along a homomorphism -/

section Pullback

variable {B : C} [GrpObj B] (f : B ⟶ A) [IsMonHom f]

/-- The sections over `V` of the pullback of an extension `E` of `A` along `f : B ⟶ A`: the
pairs `(b, u)` of a point `b` of `B` and a section `u` of `E` over `V` such that `u` lies over
`b ≫ f`. This is `GroupExtension.pullbackSubgroup` for the sections over `V`. -/
def pullbackSubgroup (V : (Over U)ᵒᵖ) : Subgroup ((V.unop.left ⟶ B) × W.middle.obj V) :=
  ((IsMonHom.monoidHom f V.unop.left).comp (MonoidHom.fst _ _)).eqLocus
    ((W.rightHom.app V).hom.comp (MonoidHom.snd _ _))

/-- A pair `(b, u)` is a section of the pulled-back extension exactly when `u` lies over
`b ≫ f`. -/
@[simp]
lemma mem_pullbackSubgroup_iff {V : (Over U)ᵒᵖ} {p : (V.unop.left ⟶ B) × W.middle.obj V} :
    p ∈ W.pullbackSubgroup f V ↔ p.1 ≫ f = (W.rightHom.app V).hom p.2 :=
  Iff.rfl

/-- Restricting both components of a section `(b, u)` of the pulled-back extension along
`g : V ⟶ V'` in `(C/U)ᵒᵖ` gives a section over `V'`. -/
lemma map_mem_pullbackSubgroup {V V' : (Over U)ᵒᵖ} (g : V ⟶ V')
    {p : (V.unop.left ⟶ B) × W.middle.obj V} (hp : p ∈ W.pullbackSubgroup f V) :
    (g.unop.left ≫ p.1, (W.middle.map g).hom p.2) ∈ W.pullbackSubgroup f V' := by
  rw [mem_pullbackSubgroup_iff] at hp ⊢
  rw [NatTrans.naturality_apply W.rightHom g p.2, Category.assoc, hp]
  rfl

/-- For a point `m` of `M`, the pair `(1, inl m)` is a section of the pulled-back extension. -/
lemma inl_mem_pullbackSubgroup {V : (Over U)ᵒᵖ} (m : V.unop.left ⟶ M) :
    ((1 : V.unop.left ⟶ B), (W.inl.app V).hom m) ∈ W.pullbackSubgroup f V := by
  rw [mem_pullbackSubgroup_iff, MonObj.one_comp]
  have hm : (W.inl.app V).hom m ∈ (W.rightHom.app V).hom.ker := by
    rw [← W.range_inl_eq_ker_rightHom]
    exact ⟨m, rfl⟩
  exact hm.symm

/-- The middle term of the pullback of an extension `E` of `A` along `f : B ⟶ A`: the fibre
product of the points of `B` and `E` over the points of `A`. -/
@[expose] def pullbackMiddle : (Over U)ᵒᵖ ⥤ GrpCat.{v} where
  obj V := GrpCat.of (W.pullbackSubgroup f V)
  map {V V'} g := GrpCat.ofHom <|
    ((((((Over.forget U).op ⋙ yonedaGrpObj B).map g).hom.prodMap (W.middle.map g).hom).comp
      (W.pullbackSubgroup f V).subtype).codRestrict _
      fun p ↦ W.map_mem_pullbackSubgroup f g p.property)
  map_id V := by
    ext p
    exacts [Category.id_comp _, congrArg (fun φ ↦ φ.hom p.val.2) (W.middle.map_id V)]
  map_comp g g' := by
    ext p
    exacts [Category.assoc _ _ _, congrArg (fun φ ↦ φ.hom p.val.2) (W.middle.map_comp g g')]

/-- Restriction in the middle term of the pulled-back extension acts componentwise. -/
@[simp]
lemma coe_pullbackMiddle_map_apply {V V' : (Over U)ᵒᵖ} (g : V ⟶ V')
    (p : W.pullbackSubgroup f V) :
    Subtype.val (((W.pullbackMiddle f).map g).hom p) =
      (g.unop.left ≫ p.val.1, (W.middle.map g).hom p.val.2) :=
  (rfl)

/-- The fibre product of the points of `B` with a sheaf of groups `E` over the points of `A` is a
sheaf, for a subcanonical topology: sections glue componentwise, and the glued point `b` of `B`
and section `u` of `E` satisfy `b ≫ f = π u`, for the projection `π` of `E`, because the points
of `A` form a separated presheaf. -/
lemma isSheaf_pullbackMiddle [J.Subcanonical] :
    Presheaf.IsSheaf (J.over U) (W.pullbackMiddle f) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat.{v}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro V S hS x hx
  -- `forget` preserves the limits of the size of the sheaf condition for `J.over U`
  have : Limits.PreservesLimitsOfSize.{v, max u v} (forget GrpCat.{v}) :=
    GrpCat.forget_preservesLimitsOfSize.{max u v, v, v}
  have hE := (isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget GrpCat.{v}) W.isSheaf)
  let x₁ : Presieve.FamilyOfElements ((Over.forget U).op ⋙ yoneda.obj B) S.arrows :=
    fun _ g hg ↦ (x g hg).val.1
  let x₂ : Presieve.FamilyOfElements (W.middle ⋙ forget GrpCat.{v}) S.arrows :=
    fun _ g hg ↦ (x g hg).val.2
  have hx₁ : x₁.Compatible := fun _ _ _ g₁ g₂ _ _ h₁ h₂ h ↦
    congrArg (fun p ↦ p.val.1) (hx g₁ g₂ h₁ h₂ h)
  have hx₂ : x₂.Compatible := fun _ _ _ g₁ g₂ _ _ h₁ h₂ h ↦
    congrArg (fun p ↦ p.val.2) (hx g₁ g₂ h₁ h₂ h)
  obtain ⟨b, hb, hb'⟩ := J.isSheaf_over_forget_op_comp_yoneda_obj U B S hS x₁ hx₁
  obtain ⟨u, hu, hu'⟩ := hE S hS x₂ hx₂
  -- the glued components are compatible, since points of `A` are determined locally
  have hbu : b ≫ f = (W.rightHom.app (op V)).hom u := by
    let y : Presieve.FamilyOfElements ((Over.forget U).op ⋙ yoneda.obj A) S.arrows :=
      fun _ g hg ↦ (x g hg).val.1 ≫ f
    refine (J.isSheaf_over_forget_op_comp_yoneda_obj U A S hS).isSeparatedFor y _ _
      (fun _ g hg ↦ ?_)
      (fun _ g hg ↦ ?_)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hb g hg))
    · refine (NatTrans.naturality_apply W.rightHom g.op u).symm.trans ?_
      exact (congrArg (W.rightHom.app _).hom (hu g hg)).trans (x g hg).property.symm
  refine ⟨⟨(b, u), hbu⟩, fun _ g hg ↦ Subtype.ext (Prod.ext (hb g hg) (hu g hg)), fun y hy ↦ ?_⟩
  exact Subtype.ext (Prod.ext (hb' _ fun _ g hg ↦ congrArg (fun p ↦ p.val.1) (hy g hg))
    (hu' _ fun _ g hg ↦ congrArg (fun p ↦ p.val.2) (hy g hg)))

variable [BraidedCategory C] [IsCommMonObj B] [J.Subcanonical]

/-- **The pullback of a commutator extension along a homomorphism.** For a homomorphism
`f : B ⟶ A` from a commutative group object, the fibre product of the points of `B` with an
extension `1 → M → E → A → 1` over `U` is an extension `1 → M → B ×_A E → B → 1`, whose
commutator pairing is the restriction `(f ⊗ₘ f) ≫ e` of `e` to `B`; the topology `J` is
subcanonical, so that the fibre product is a sheaf. Its inclusion is `m ↦ (1, inl m)` and its
projection is the first coordinate. This is `GroupExtension.pullback` for sheaves of groups, with
a locally surjective projection. -/
@[expose] def pullback : CommutatorExtension J ((f ⊗ₘ f) ≫ e) U where
  middle := W.pullbackMiddle f
  isSheaf := W.isSheaf_pullbackMiddle f
  inl :=
    { app V := GrpCat.ofHom <|
        ((1 : (V.unop.left ⟶ M) →* (V.unop.left ⟶ B)).prod (W.inl.app V).hom).codRestrict _
          (W.inl_mem_pullbackSubgroup f)
      naturality V V' g := by
        ext m
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact (MonObj.comp_one _).symm
        · exact NatTrans.naturality_apply W.inl g m }
  rightHom :=
    { app V := GrpCat.ofHom ((MonoidHom.fst _ _).comp (W.pullbackSubgroup f V).subtype)
      naturality V V' g := rfl }
  inl_injective V m m' h := W.inl_injective V (congrArg (fun p ↦ p.val.2) h)
  range_inl_eq_ker_rightHom V := by
    ext ⟨⟨b, u⟩, hbu⟩
    refine ⟨fun ⟨m, hm⟩ ↦ MonoidHom.mem_ker.2 (congrArg (fun p ↦ p.val.1) hm).symm,
      fun hb ↦ ?_⟩
    obtain rfl : b = 1 := hb
    have hu : u ∈ (W.rightHom.app V).hom.ker := ((MonObj.one_comp f).symm.trans hbu).symm
    rw [← W.range_inl_eq_ker_rightHom] at hu
    obtain ⟨m, rfl⟩ := hu
    exact ⟨m, rfl⟩
  commute_inl V m p :=
    Subtype.ext (Prod.ext (Commute.one_left p.val.1).eq (W.commute_inl V m p.val.2).eq)
  isLocallySurjective_rightHom := ⟨fun {V} b ↦ by
    refine (J.over U).superset_covering ?_ (W.imageSieve_mem (b ≫ f))
    intro V' g hg
    obtain ⟨u, hu⟩ := W.exists_rightHom_eq hg
    exact ⟨⟨(g.left ≫ b, u), (Category.assoc _ _ _).trans hu.symm⟩, rfl⟩⟩
  commutatorElement_eq V p q := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
    · have h := W.commutatorElement_eq V p.val.2 q.val.2
      rw [← (W.mem_pullbackSubgroup_iff f).1 p.property,
        ← (W.mem_pullbackSubgroup_iff f).1 q.property, ← lift_map_assoc] at h
      exact h

@[simp]
lemma pullback_middle : (W.pullback f).middle = W.pullbackMiddle f :=
  (rfl)

/-- The projection of the pulled-back extension to `B` is the first coordinate. -/
lemma pullback_rightHom_app_apply (V : (Over U)ᵒᵖ) (p : W.pullbackSubgroup f V) :
    ((W.pullback f).rightHom.app V).hom p = p.val.1 :=
  (rfl)

/-- The inclusion of `M` into the pulled-back extension is `m ↦ (1, inl m)`. -/
lemma coe_pullback_inl_app_apply (V : (Over U)ᵒᵖ) (m : V.unop.left ⟶ M) :
    Subtype.val (((W.pullback f).inl.app V).hom m) = (1, (W.inl.app V).hom m) :=
  (rfl)

end Pullback

/-! ### Relabelling the kernel -/

section RelabelKer

variable {M' : C} [GrpObj M'] (φ : M' ≅ M) [IsMonHom φ.hom]

/-- **Relabelling the kernel of a commutator extension.** Along an isomorphism `φ : M' ≅ M` of
group objects, an extension `1 → M → E → A → 1` with commutator pairing `e` becomes an extension
`1 → M' → E → A → 1` with the same middle term and projection, whose inclusion is
`m' ↦ inl (m' ≫ φ)` and whose commutator pairing is `e ≫ φ⁻¹`. This is `GroupExtension.relabelKer`
for sheaves of groups, with the same direction of `φ`. -/
@[expose] def relabelKer : CommutatorExtension J (e ≫ φ.inv) U where
  middle := W.middle
  isSheaf := W.isSheaf
  inl :=
    { app V := GrpCat.ofHom (IsMonHom.monoidHom φ.hom V.unop.left) ≫ W.inl.app V
      naturality V V' g := by
        ext m
        exact (congrArg (W.inl.app V').hom (Category.assoc _ _ _)).trans
          (NatTrans.naturality_apply W.inl g (IsMonHom.monoidHom φ.hom _ m)) }
  rightHom := W.rightHom
  inl_injective V m m' h := (cancel_mono φ.hom).1 (W.inl_injective V h)
  range_inl_eq_ker_rightHom V := by
    rw [← W.range_inl_eq_ker_rightHom V]
    ext u
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m ≫ φ.hom, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m ≫ φ.inv, ?_⟩⟩
    have h (x : V.unop.left ⟶ M) : (x ≫ φ.inv) ≫ φ.hom = x := by simp
    exact (congrArg (W.inl.app V).hom (h m)).trans hm
  commute_inl V m u := W.commute_inl V (m ≫ φ.hom) u
  isLocallySurjective_rightHom := W.isLocallySurjective_rightHom
  commutatorElement_eq V u v := by
    refine (W.commutatorElement_eq V u v).trans (congrArg (W.inl.app V).hom ?_)
    have h (x : V.unop.left ⟶ A ⊗ A) : x ≫ e = (x ≫ e ≫ φ.inv) ≫ φ.hom := by simp
    exact h _

@[simp]
lemma relabelKer_middle : (W.relabelKer φ).middle = W.middle :=
  (rfl)

@[simp]
lemma relabelKer_rightHom : (W.relabelKer φ).rightHom = W.rightHom :=
  (rfl)

/-- The inclusion of `M'` into the relabelled extension is `m' ↦ inl (m' ≫ φ)`. -/
lemma relabelKer_inl_app_apply (V : (Over U)ᵒᵖ) (m : V.unop.left ⟶ M') :
    ((W.relabelKer φ).inl.app V).hom m = (W.inl.app V).hom (m ≫ φ.hom) :=
  (rfl)

/-- **Pushout of a commutator extension along inversion.** For commutative `M`, relabelling the
kernel along the inversion `m ↦ m⁻¹` of `M` keeps the middle term and the projection and inverts
the commutator pairing. -/
abbrev inv [BraidedCategory C] [IsCommMonObj M] : CommutatorExtension J e⁻¹ U :=
  W.relabelKer ⟨ι[M], ι[M], GrpObj.inv_comp_inv M, GrpObj.inv_comp_inv M⟩

end RelabelKer

end CommutatorExtension

namespace IsStronglyAlternating

variable {e : A ⊗ A ⟶ M}

/-- If `e` is strongly alternating and `J` is subcanonical, two morphisms `y`, `y' : T ⟶ M`
are equal as soon as `g ≫ y = g ≫ y'` for every `g : V ⟶ T` such that `V` maps to an object `U`
carrying a `CommutatorExtension J e U`: these `g` contain the pullback to `T` of the covering
sieve of the terminal object, and morphisms into `M` can be compared locally. -/
private lemma hom_ext [J.Subcanonical] (he : IsStronglyAlternating J e) {T : C} {y y' : T ⟶ M}
    (h : ∀ ⦃V U : C⦄ (g : V ⟶ T) (_ : V ⟶ U), CommutatorExtension J e U → g ≫ y = g ≫ y') :
    y = y' := by
  obtain ⟨R, hR, hW⟩ := he
  refine GrothendieckTopology.hom_ext_of_mem (J.pullback_stable (toUnit T) hR) fun V g hg ↦ ?_
  obtain ⟨U, k, f, hf, -⟩ := hg
  obtain ⟨W⟩ := hW f hf
  exact h g k W

/-- A strongly alternating morphism is alternating, for a subcanonical topology: `e(x, x) = 1`
for every point `x` of `A`. -/
theorem isAlternating [J.Subcanonical] (he : IsStronglyAlternating J e) : IsAlternating e := by
  refine isAlternating_def.2 fun T a ↦ he.hom_ext fun V U g h W ↦ ?_
  rw [comp_one, comp_lift_assoc]
  exact W.lift_self_comp_eq_one (V := Over.mk h) (g ≫ a)

/-- A strongly alternating morphism is bilinear, for a subcanonical topology. -/
theorem isBilinear [J.Subcanonical] (he : IsStronglyAlternating J e) : IsBilinear e where
  lift_mul_left {T} a a' b := by
    refine he.hom_ext fun V U g h W ↦ ?_
    simp only [comp_lift_assoc, comp_mul]
    exact W.lift_mul_left_comp (V := Over.mk h) (g ≫ a) (g ≫ a') (g ≫ b)
  lift_mul_right {T} a b b' := by
    refine he.hom_ext fun V U g h W ↦ ?_
    simp only [comp_lift_assoc, comp_mul]
    exact W.lift_mul_right_comp (V := Over.mk h) (g ≫ a) (g ≫ b) (g ≫ b')

/-- A strongly alternating morphism is skew-symmetric, for a subcanonical topology. -/
theorem isSkewSymmetric [J.Subcanonical] (he : IsStronglyAlternating J e) :
    IsSkewSymmetric e :=
  he.isAlternating.isSkewSymmetric he.isBilinear

/-- **Restriction of a strongly alternating pairing.** If `e : A ⊗ A ⟶ M` is strongly
alternating and `f : B ⟶ A` is a homomorphism from a commutative group object, then the restricted
pairing `(f ⊗ₘ f) ≫ e` on `B` is strongly alternating, for a subcanonical topology: each local
extension of `A` pulls back to `B` (`TauCeti.CategoryTheory.CommutatorExtension.pullback`). This
is the restriction statement accompanying Boxer–Calegari–Gee–Pilloni, Remark 10.3.2 and (10.3.3),
there for finite flat group schemes and pullback of central extensions. -/
theorem tensorHom_comp [BraidedCategory C] [J.Subcanonical] (he : IsStronglyAlternating J e)
    {B : C} [GrpObj B] [IsCommMonObj B] (f : B ⟶ A) [IsMonHom f] :
    IsStronglyAlternating J ((f ⊗ₘ f) ≫ e) :=
  let ⟨R, hR, hW⟩ := he
  ⟨R, hR, fun _ g hg ↦ (hW g hg).map (·.pullback f)⟩

/-- If `e : A ⊗ A ⟶ M` is strongly alternating, so is `e ≫ φ` for every isomorphism `φ : M ≅ M'`
of group objects: each local extension is relabelled along `φ⁻¹ : M' ≅ M`
(`TauCeti.CategoryTheory.CommutatorExtension.relabelKer`). -/
theorem comp_iso (he : IsStronglyAlternating J e) {M' : C} [GrpObj M'] (φ : M ≅ M')
    [IsMonHom φ.hom] : IsStronglyAlternating J (e ≫ φ.hom) :=
  have : IsMonHom φ.symm.hom := inferInstanceAs (IsMonHom φ.inv)
  let ⟨R, hR, hW⟩ := he
  ⟨R, hR, fun _ g hg ↦ (hW g hg).map (·.relabelKer φ.symm)⟩

/-- **Inverse of a strongly alternating pairing.** If `e : A ⊗ A ⟶ M` is strongly alternating
and `M` is commutative, then so is `e⁻¹ = e ≫ ι`: this is `comp_iso` for the inversion of `M`,
whose local extensions are the pushouts `TauCeti.CategoryTheory.CommutatorExtension.inv`. -/
theorem inv [BraidedCategory C] [IsCommMonObj M] (he : IsStronglyAlternating J e) :
    IsStronglyAlternating J e⁻¹ :=
  he.comp_iso ⟨ι[M], ι[M], GrpObj.inv_comp_inv M, GrpObj.inv_comp_inv M⟩

end IsStronglyAlternating

end TauCeti.CategoryTheory
