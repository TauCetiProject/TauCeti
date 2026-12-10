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

A central extension of sheaves of groups `1 → M → E → A → 1` determines a pairing on `A`: for
two local sections `x`, `y` of `A`, choose lifts `u`, `v` to `E`; the commutator
`u * v * u⁻¹ * v⁻¹` lies in `M` and does not depend on the lifts. A morphism `e : A ⊗ A ⟶ M` is
*strongly alternating* (`TauCeti.CategoryTheory.IsStronglyAlternating`) if, locally on the
base, it is the commutator pairing of such an extension. This is the property enjoyed by the
commutator pairing of a theta group. It implies the identity `e(x, x) = 1` on all points
(`TauCeti.CategoryTheory.IsAlternating`), which in turn implies skew symmetry for bilinear `e`
(`TauCeti.CategoryTheory.IsAlternating.isSkewSymmetric`).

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

## Main definitions

* `TauCeti.CategoryTheory.CommutatorExtension J e U`: a central extension of `A` by `M` over
  `U`, as a sheaf of groups on `C/U`, whose commutator pairing is `e`.
* `TauCeti.CategoryTheory.IsStronglyAlternating J e`: such extensions exist over the members of
  a family covering the terminal object.

## Main results

* `TauCeti.CategoryTheory.CommutatorExtension.lift_self_comp_eq_one`,
  `TauCeti.CategoryTheory.CommutatorExtension.lift_mul_left_comp` and
  `TauCeti.CategoryTheory.CommutatorExtension.lift_mul_right_comp`: the commutator pairing of an
  extension over `U` is alternating and bilinear on points over `U`.
* `TauCeti.CategoryTheory.CommutatorExtension.isStronglyAlternating`: an extension over the
  terminal object makes `e` strongly alternating.
* `TauCeti.CategoryTheory.IsStronglyAlternating.isAlternating`,
  `TauCeti.CategoryTheory.IsStronglyAlternating.isBilinear` and
  `TauCeti.CategoryTheory.IsStronglyAlternating.isSkewSymmetric`.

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
  commutator_eq (V : (Over U)ᵒᵖ) (u v : middle.obj V) :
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

/-- A member `g : V' ⟶ V` of the image sieve of a point `x` of `A` over `V` gives a section of
the extension over `V'` lifting `g.left ≫ x`. -/
private lemma exists_rightHom_eq {V V' : Over U} {x : V.left ⟶ A} {g : V' ⟶ V}
    (hg : Presheaf.imageSieve W.rightHom x g) :
    ∃ u : W.middle.obj (op V'), (W.rightHom.app _).hom u = g.left ≫ x :=
  hg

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
  rw [← NatTrans.naturality_apply W.inl g.op m, ← NatTrans.naturality_apply W.inl g.op m']
  exact congrArg (W.inl.app (op V')).hom (h g hg)

/-- `e` vanishes on the image of a point `x` of `A` over `U` whenever `x` lifts to the
extension. -/
private lemma lift_self_comp_eq_one_of_rightHom_eq {V : Over U} (u : W.middle.obj (op V))
    {x : V.left ⟶ A} (hu : (W.rightHom.app _).hom u = x) : lift x x ≫ e = 1 := by
  apply W.inl_injective (op V)
  rw [W.inl_one, ← hu, ← W.commutator_eq, commutatorElement_self]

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
  rw [W.commutator_eq (op V) u' v, (W.commute_inl (op V) _ u).symm.mul_inv_cancel,
    W.commutator_eq (op V) (u * u') v, W.commutator_eq (op V) u v, W.rightHom_mul_eq hu hu', hu,
    hu', hv] at h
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
  rw [mul_assoc _ v, mul_assoc _ (v * _), W.commutator_eq (op V) u v',
    (W.commute_inl (op V) _ v).symm.mul_inv_cancel, W.commutator_eq (op V) u (v * v'),
    W.commutator_eq (op V) u v, W.rightHom_mul_eq hv hv', hu, hv, hv'] at h
  rw [h, W.inl_mul]

include W in
/-- The commutator pairing of an extension over `U` is multiplicative in the first variable on
points over `U`. -/
theorem lift_mul_left_comp {V : Over U} (x x' y : V.left ⟶ A) :
    lift (x * x') y ≫ e = (lift x y ≫ e) * (lift x' y ≫ e) := by
  have hS := (J.over U).intersection_covering
    ((J.over U).intersection_covering (W.imageSieve_mem x) (W.imageSieve_mem x'))
    (W.imageSieve_mem y)
  refine W.eq_of_forall_left_comp_eq hS fun V' g ⟨⟨hgx, hgx'⟩, hgy⟩ ↦ ?_
  obtain ⟨u, hu⟩ := W.exists_rightHom_eq hgx
  obtain ⟨u', hu'⟩ := W.exists_rightHom_eq hgx'
  obtain ⟨v, hv⟩ := W.exists_rightHom_eq hgy
  simp only [comp_lift_assoc, comp_mul]
  exact W.lift_mul_left_comp_of_rightHom_eq hu hu' hv

include W in
/-- The commutator pairing of an extension over `U` is multiplicative in the second variable on
points over `U`. -/
theorem lift_mul_right_comp {V : Over U} (x y y' : V.left ⟶ A) :
    lift x (y * y') ≫ e = (lift x y ≫ e) * (lift x y' ≫ e) := by
  have hS := (J.over U).intersection_covering
    ((J.over U).intersection_covering (W.imageSieve_mem x) (W.imageSieve_mem y))
    (W.imageSieve_mem y')
  refine W.eq_of_forall_left_comp_eq hS fun V' g ⟨⟨hgx, hgy⟩, hgy'⟩ ↦ ?_
  obtain ⟨u, hu⟩ := W.exists_rightHom_eq hgx
  obtain ⟨v, hv⟩ := W.exists_rightHom_eq hgy
  obtain ⟨v', hv'⟩ := W.exists_rightHom_eq hgy'
  simp only [comp_lift_assoc, comp_mul]
  exact W.lift_mul_right_comp_of_rightHom_eq hu hv hv'

/-- A central extension over the terminal object whose commutator pairing is `e` makes `e`
strongly alternating. -/
theorem isStronglyAlternating (W : CommutatorExtension J e (𝟙_ C)) : IsStronglyAlternating J e :=
  ⟨.singleton (𝟙 _), by simp [J.top_mem], fun _ _ hf ↦ by cases hf; exact ⟨W⟩⟩

end CommutatorExtension

namespace IsStronglyAlternating

variable {e : A ⊗ A ⟶ M}

/-- If `e` is strongly alternating, every object `T` has a covering sieve all of whose members
`g : V ⟶ T` factor, as objects of `C`, through an object carrying a commutator extension:
there is a morphism `h : V ⟶ U` and a `CommutatorExtension J e U`. -/
private lemma exists_mem_forall {T : C} (he : IsStronglyAlternating J e) :
    ∃ S ∈ J T, ∀ ⦃V : C⦄ (g : V ⟶ T), S g →
      ∃ (U : C) (_ : V ⟶ U), Nonempty (CommutatorExtension J e U) := by
  obtain ⟨R, hR, hW⟩ := he
  refine ⟨(Sieve.generate R).pullback (toUnit T), J.pullback_stable _ hR, fun V g hg ↦ ?_⟩
  obtain ⟨U, h, f, hf, -⟩ := hg
  exact ⟨U, h, hW f hf⟩

/-- A strongly alternating morphism is alternating, for a subcanonical topology: `e(x, x) = 1`
for every point `x` of `A`. -/
theorem isAlternating [J.Subcanonical] (he : IsStronglyAlternating J e) : IsAlternating e := by
  refine isAlternating_def.2 fun T a ↦ ?_
  obtain ⟨S, hS, hSW⟩ := he.exists_mem_forall (T := T)
  refine GrothendieckTopology.hom_ext_of_mem hS fun V g hg ↦ ?_
  obtain ⟨U, h, ⟨W⟩⟩ := hSW g hg
  rw [comp_one, comp_lift_assoc]
  exact W.lift_self_comp_eq_one (V := Over.mk h) (g ≫ a)

/-- A strongly alternating morphism is bilinear, for a subcanonical topology. -/
theorem isBilinear [J.Subcanonical] (he : IsStronglyAlternating J e) : IsBilinear e where
  lift_mul_left {T} a a' b := by
    obtain ⟨S, hS, hSW⟩ := he.exists_mem_forall (T := T)
    refine GrothendieckTopology.hom_ext_of_mem hS fun V g hg ↦ ?_
    obtain ⟨U, h, ⟨W⟩⟩ := hSW g hg
    simp only [comp_lift_assoc, comp_mul]
    exact W.lift_mul_left_comp (V := Over.mk h) (g ≫ a) (g ≫ a') (g ≫ b)
  lift_mul_right {T} a b b' := by
    obtain ⟨S, hS, hSW⟩ := he.exists_mem_forall (T := T)
    refine GrothendieckTopology.hom_ext_of_mem hS fun V g hg ↦ ?_
    obtain ⟨U, h, ⟨W⟩⟩ := hSW g hg
    simp only [comp_lift_assoc, comp_mul]
    exact W.lift_mul_right_comp (V := Over.mk h) (g ≫ a) (g ≫ b) (g ≫ b')

/-- A strongly alternating morphism is skew-symmetric, for a subcanonical topology. -/
theorem isSkewSymmetric [J.Subcanonical] (he : IsStronglyAlternating J e) :
    IsSkewSymmetric e :=
  he.isAlternating.isSkewSymmetric he.isBilinear

end IsStronglyAlternating

end TauCeti.CategoryTheory
