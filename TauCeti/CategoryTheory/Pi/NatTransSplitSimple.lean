/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Pi.Multilinear

/-!
# Natural transformations between multilinear functors on split semisimple categories

Let `C : J → Type*` be a finite family of `R`-linear categories over a commutative semiring `R`,
and suppose that each `C j` has a split simple family `S j : ι j → C j`
(`TauCeti.IsSplitSimpleFamily`): the members have endomorphisms the scalars `R`, there are no
nonzero morphisms between distinct members, and every object is a finite biproduct of members.
Over an algebraically closed field, the representatives of the simple classes of a finite
semisimple category with finite-dimensional endomorphism spaces form such a family
(`TauCeti.isSplitSimpleFamily_simpleClasses`).

For `R`-multilinear functors `Φ Ψ : (∀ j, C j) ⥤ D` (`CategoryTheory.Functor.Multilinear`),
restricting a natural transformation `Φ ⟶ Ψ` to the tuples `(S j (s j))ⱼ` of members is an
`R`-linear equivalence

`(Φ ⟶ Ψ) ≃ₗ[R] ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j))`

(`TauCeti.IsSplitSimpleFamily.natTransEquiv`). No compatibility between the components is
required: a family of morphisms at the tuples of members is automatically natural with respect to
all morphisms between such tuples (`TauCeti.IsSplitSimpleFamily.map_comp_eq_comp_map`), because
such a morphism has a zero entry unless the two tuples agree, in which case each entry is a scalar
and multilinearity turns it into the product of the scalars. The inverse extends a family `η` to
an object `X` through any decompositions `∑ₖ pⱼₖ ≫ qⱼₖ = 𝟙 (X j)` with `pⱼₖ : X j ⟶ S j (fⱼ k)`:
its component at `X` is

`∑ₘ Φ.map (pⱼ (mⱼ))ⱼ ≫ η (fⱼ (mⱼ))ⱼ ≫ Ψ.map (qⱼ (mⱼ))ⱼ`,

summed over all choices `m` of one index in each entry, whatever the decompositions
(`TauCeti.IsSplitSimpleFamily.natTransEquiv_symm_apply_app`).

Linearity in each variable, rather than additivity alone, is needed. Over an algebraic closure of
`𝔽₂`, the Frobenius twist of vector spaces, which squares the entries of matrices, is additive but
not linear. Naturality with respect to multiplication by `a` with `a² ≠ a` forces every natural
transformation from the identity functor to it to vanish, although the morphisms from the simple
object to its image form a one-dimensional space.

Consequently, when there are finitely many members and the morphism spaces of `D` are finite
modules, so is every module of natural transformations between multilinear functors
(`TauCeti.IsSplitSimpleFamily.finite_natTrans`).

## Main declarations

* `TauCeti.IsSplitSimpleFamily.map_comp_eq_comp_map`: every family of morphisms at the tuples of
  members is natural with respect to the morphisms between them;
* `TauCeti.IsSplitSimpleFamily.natTransEquiv`: restriction of natural transformations to the
  tuples of members, as an `R`-linear equivalence, with `natTransEquiv_apply`,
  `natTransEquiv_symm_apply_app_self` and `natTransEquiv_symm_apply_app`;
* `TauCeti.IsSplitSimpleFamily.finite_natTrans`: finiteness of the module of natural
  transformations.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, §3.4, where cochains of the
  Davydov–Yetter complex are evaluated on tuples of simple objects.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v₁ v₂ u₁ u₂

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R] {J : Type w} {C : J → Type u₁} [∀ j, Category.{v₁} (C j)]
  [∀ j, Preadditive (C j)] [∀ j, Linear R (C j)] [∀ j, HasFiniteBiproducts (C j)]
  {ι : J → Type*} {S : ∀ j, ι j → C j}
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]
  {Φ Ψ : (∀ j, C j) ⥤ D} [Φ.Multilinear R] [Ψ.Multilinear R]

/-- **Automatic naturality.** A family of morphisms `η s : Φ (S s) ⟶ Ψ (S s)` at the tuples of
members of split simple families is natural with respect to every morphism between such tuples,
for `R`-multilinear functors `Φ` and `Ψ`. -/
theorem map_comp_eq_comp_map [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {s t : ∀ j, ι j} (g : ∀ j, S j (s j) ⟶ S j (t j)) :
    Φ.map g ≫ η t = η s ≫ Ψ.map g := by
  have := Fintype.ofFinite J
  by_cases hst : s = t
  · -- Equal tuples: every entry of `g` is a scalar, so both sides are a scalar multiple of `η s`.
    subst hst
    choose c hc using fun j ↦
      End.exists_smul_id_eq_of_surjective ((hS j).bijective_algebraMap (s j)).2 (g j)
    obtain rfl : g = fun j ↦ c j • 𝟙 (S j (s j)) := funext fun j ↦ (hc j).symm
    rw [Φ.map_pi_smul_id, Ψ.map_pi_smul_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  · -- Distinct tuples: some entry of `g` is zero by hom-orthogonality, so both sides vanish.
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := by
      by_contra! h
      exact hst (funext h)
    have h0 : g j = 0 := (hS j).homOrthogonal.eq_zero hj (g j)
    have hΦ := (Φ.mapMultilinearMap R _ _).map_coord_zero j h0
    have hΨ := (Ψ.mapMultilinearMap R _ _).map_coord_zero j h0
    rw [Functor.mapMultilinearMap_apply] at hΦ hΨ
    rw [hΦ, hΨ, zero_comp, comp_zero]

/-! ### Decompositions of the identity through members -/

/-- A decomposition `∑ₖ p k ≫ q k = 𝟙 X` of the identity of `X` through members of the family
`S`, indexed by a finite type. -/
private structure Decomp {C : Type u₁} [Category.{v₁} C] [Preadditive C] {ι : Type*}
    (S : ι → C) (X : C) where
  /-- The index type of the summands. -/
  K : Type w'
  /-- The index type is finite. -/
  [fintype : Fintype K]
  /-- The member through which each summand factors. -/
  index : K → ι
  /-- The projections onto the summands. -/
  p (k : K) : X ⟶ S (index k)
  /-- The inclusions of the summands. -/
  q (k : K) : S (index k) ⟶ X
  sum_p_comp_q : ∑ k, p k ≫ q k = 𝟙 X

attribute [instance] Decomp.fintype

/-- A split simple family gives a decomposition of the identity of every object. -/
private theorem nonempty_decomp {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear R C] [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
    (X : C) : Nonempty (Decomp.{0} S X) :=
  let ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id X
  ⟨⟨K, f, p, q, hpq⟩⟩

/-- The trivial decomposition of the identity of a member. -/
private abbrev Decomp.self {C : Type u₁} [Category.{v₁} C] [Preadditive C] {ι : Type*}
    (S : ι → C) (i : ι) : Decomp.{0} S (S i) :=
  ⟨Unit, fun _ ↦ i, fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, by simp⟩

section Extension

variable [Fintype J] [DecidableEq J]

section Expansion

variable (R)
include R

omit [∀ j, HasFiniteBiproducts (C j)] in
/-- Through decompositions `d` of the entries of `X`, `Φ.map h` for `h : X ⟶ Z` is the sum over
choices `m` of `Φ.map (p m) ≫ Φ.map (q m ≫ h)`. -/
private theorem map_eq_sum_left {X Z : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j))
    (h : ∀ j, X j ⟶ Z j) :
    Φ.map h = ∑ m : ∀ j, (d j).K,
      Φ.map (fun j ↦ (d j).p (m j)) ≫ Φ.map (fun j ↦ (d j).q (m j) ≫ h j) := by
  have hh : h = fun j ↦ ∑ k, (d j).p k ≫ (d j).q k ≫ h j := funext fun j ↦ by
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, (d j).sum_p_comp_q, Category.id_comp]
  conv_lhs => rw [hh, ← Functor.mapMultilinearMap_apply R, MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun m _ ↦
    (Φ.mapMultilinearMap_apply R _ _ _).trans (Φ.map_pi_comp _ _)

omit [∀ j, HasFiniteBiproducts (C j)] in
/-- Through decompositions `d` of the entries of `Y`, `Ψ.map h` for `h : Z ⟶ Y` is the sum over
choices `m` of `Ψ.map (h ≫ p m) ≫ Ψ.map (q m)`. -/
private theorem map_eq_sum_right {Y Z : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (Y j))
    (h : ∀ j, Z j ⟶ Y j) :
    Ψ.map h = ∑ m : ∀ j, (d j).K,
      Ψ.map (fun j ↦ h j ≫ (d j).p (m j)) ≫ Ψ.map (fun j ↦ (d j).q (m j)) := by
  have hh : h = fun j ↦ ∑ k, (h j ≫ (d j).p k) ≫ (d j).q k := funext fun j ↦ by
    simp_rw [Category.assoc, ← Preadditive.comp_sum, (d j).sum_p_comp_q, Category.comp_id]
  conv_lhs => rw [hh, ← Functor.mapMultilinearMap_apply R, MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun m _ ↦
    (Ψ.mapMultilinearMap_apply R _ _ _).trans (Ψ.map_pi_comp _ _)

end Expansion

variable (Φ Ψ) in
/-- The extension of a family `η` at the tuples of members to an object `X`, through
decompositions `d` of the entries of `X`. -/
private def extendApp (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {X : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j)) : Φ.obj X ⟶ Ψ.obj X :=
  ∑ m : ∀ j, (d j).K, Φ.map (fun j ↦ (d j).p (m j)) ≫ η (fun j ↦ (d j).index (m j)) ≫
    Ψ.map (fun j ↦ (d j).q (m j))

/-- The extension is natural, whatever the decompositions at the source and the target. -/
private theorem map_comp_extendApp (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {X Y : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j)) (d' : ∀ j, Decomp.{w''} (S j) (Y j))
    (f : X ⟶ Y) :
    Φ.map f ≫ extendApp Φ Ψ η d' = extendApp Φ Ψ η d ≫ Ψ.map f := by
  -- Expand `Φ.map (f ≫ p' m')` through `d` and `Ψ.map (q m ≫ f)` through `d'`; the terms of
  -- the resulting double sums agree by automatic naturality.
  have key : ∀ (m : ∀ j, (d j).K) (m' : ∀ j, (d' j).K),
      Φ.map (fun j ↦ (d j).q (m j) ≫ f j ≫ (d' j).p (m' j)) ≫ η (fun j ↦ (d' j).index (m' j)) =
        η (fun j ↦ (d j).index (m j)) ≫ Ψ.map (fun j ↦ (d j).q (m j) ≫ f j ≫ (d' j).p (m' j)) :=
    fun m m' ↦ map_comp_eq_comp_map hS η _
  calc _ = ∑ m' : ∀ j, (d' j).K, ∑ m : ∀ j, (d j).K, Φ.map (fun j ↦ (d j).p (m j)) ≫
        (Φ.map (fun j ↦ (d j).q (m j) ≫ f j ≫ (d' j).p (m' j)) ≫
          η (fun j ↦ (d' j).index (m' j))) ≫ Ψ.map (fun j ↦ (d' j).q (m' j)) := by
        rw [extendApp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [← Φ.map_comp_assoc, map_eq_sum_left R (Φ := Φ) d, Preadditive.sum_comp]
        simp only [Pi.comp_apply, Category.assoc]
    _ = ∑ m' : ∀ j, (d' j).K, ∑ m : ∀ j, (d j).K, Φ.map (fun j ↦ (d j).p (m j)) ≫
        (η (fun j ↦ (d j).index (m j)) ≫
          Ψ.map (fun j ↦ (d j).q (m j) ≫ f j ≫ (d' j).p (m' j))) ≫
            Ψ.map (fun j ↦ (d' j).q (m' j)) := by
        refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [key]
    _ = _ := by
        rw [Finset.sum_comm, extendApp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Category.assoc, Category.assoc, ← Ψ.map_comp, map_eq_sum_right R (Ψ := Ψ) d',
          Preadditive.comp_sum, Preadditive.comp_sum]
        simp only [Pi.comp_apply, Category.assoc]

omit [∀ j, HasFiniteBiproducts (C j)] in
/-- The extension at a tuple of members, through their trivial decompositions, is `η` itself. -/
private theorem extendApp_self
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j))) (s : ∀ j, ι j) :
    extendApp Φ Ψ η (fun j ↦ Decomp.self (S j) (s j)) = η s := by
  rw [extendApp, Fintype.sum_unique]
  simp only [Decomp.self, Functor.map_pi_id, Category.id_comp, Category.comp_id]

/-- The extension does not depend on the decompositions. -/
private theorem extendApp_eq (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {X : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j)) (d' : ∀ j, Decomp.{w''} (S j) (X j)) :
    extendApp Φ Ψ η d = extendApp Φ Ψ η d' := by
  simpa using (map_comp_extendApp hS η d d' (𝟙 X)).symm

section

variable (R)
include R

omit [∀ j, HasFiniteBiproducts (C j)] [Φ.Multilinear R] in
/-- The extension of the components of a natural transformation recovers the natural
transformation. -/
private theorem extendApp_app (α : Φ ⟶ Ψ) {X : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j)) :
    extendApp Φ Ψ (fun s ↦ α.app (fun j ↦ S j (s j))) d = α.app X := by
  have h := map_eq_sum_left R (Φ := Ψ) d (fun j ↦ 𝟙 (X j))
  simp only [Category.comp_id] at h
  calc extendApp Φ Ψ (fun s ↦ α.app (fun j ↦ S j (s j))) d
      = α.app X ≫ ∑ m : ∀ j, (d j).K,
          Ψ.map (fun j ↦ (d j).p (m j)) ≫ Ψ.map (fun j ↦ (d j).q (m j)) := by
        rw [extendApp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [← α.naturality_assoc]
    _ = α.app X := by
        rw [← h, Functor.map_pi_id, Category.comp_id]

end

/-- A chosen decomposition of each entry of a tuple. -/
private def chosenDecomp (hS : ∀ j, IsSplitSimpleFamily R (S j)) (X : ∀ j, C j) :
    ∀ j, Decomp.{0} (S j) (X j) :=
  fun j ↦ (nonempty_decomp (hS j) (X j)).some

end Extension

/-- The natural transformation extending a family `η` at the tuples of members, through chosen
decompositions and with a chosen `Fintype` structure on the finite index type `J`. -/
private def extend [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j))) : Φ ⟶ Ψ :=
  letI := Fintype.ofFinite J
  letI := Classical.decEq J
  { app X := extendApp Φ Ψ η (chosenDecomp hS X)
    naturality _ _ f := map_comp_extendApp hS η _ _ f }

/-- The component of the extension at `X` may be computed through any decompositions of the
entries of `X` and any `Fintype` structure on `J`. -/
private theorem extend_app [Finite J] [Fintype J] [DecidableEq J]
    (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {X : ∀ j, C j} (d : ∀ j, Decomp.{w'} (S j) (X j)) :
    (extend hS η).app X = extendApp Φ Ψ η d := by
  obtain rfl := Subsingleton.elim ‹Fintype J› (Fintype.ofFinite J)
  obtain rfl := Subsingleton.elim ‹DecidableEq J› (Classical.decEq J)
  exact letI := Fintype.ofFinite J
    letI := Classical.decEq J
    extendApp_eq hS η _ d

variable (Φ Ψ) in
/-- **Natural transformations on split semisimple products.** For `R`-multilinear functors
`Φ Ψ : (∀ j, C j) ⥤ D` and split simple families `S j` of the categories `C j`, restricting a
natural transformation to the tuples of members is an `R`-linear equivalence onto the product,
over all tuples `s` of indices, of the morphism modules `Φ (S s) ⟶ Ψ (S s)`. -/
def natTransEquiv [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j)) :
    (Φ ⟶ Ψ) ≃ₗ[R] ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)) where
  toFun α s := α.app (fun j ↦ S j (s j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun η := extend hS η
  left_inv α := by
    classical
    have := Fintype.ofFinite J
    exact NatTrans.ext (funext fun X ↦
      (extend_app hS _ (chosenDecomp hS X)).trans (extendApp_app R α (chosenDecomp hS X)))
  right_inv η := by
    classical
    have := Fintype.ofFinite J
    exact funext fun s ↦
      (extend_app hS η fun j ↦ Decomp.self (S j) (s j)).trans (extendApp_self η s)

@[simp]
theorem natTransEquiv_apply [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j)) (α : Φ ⟶ Ψ)
    (s : ∀ j, ι j) : natTransEquiv Φ Ψ hS α s = α.app (fun j ↦ S j (s j)) :=
  (rfl)

/-- The natural transformation with prescribed components `η` at the tuples of members has
component `η s` at the tuple of members indexed by `s`. -/
@[simp]
theorem natTransEquiv_symm_apply_app_self [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    (s : ∀ j, ι j) : ((natTransEquiv Φ Ψ hS).symm η).app (fun j ↦ S j (s j)) = η s :=
  congrFun ((natTransEquiv Φ Ψ hS).apply_symm_apply η) s

/-- The natural transformation with prescribed components `η` at the tuples of members has
component `∑ₘ Φ.map (pⱼ (mⱼ))ⱼ ≫ η (fⱼ (mⱼ))ⱼ ≫ Ψ.map (qⱼ (mⱼ))ⱼ` at `X`, for any decompositions
`∑ₖ pⱼ k ≫ qⱼ k = 𝟙 (X j)` of the identities of the entries through members. -/
theorem natTransEquiv_symm_apply_app [Fintype J] [DecidableEq J]
    (hS : ∀ j, IsSplitSimpleFamily R (S j))
    (η : ∀ s : ∀ j, ι j, Φ.obj (fun j ↦ S j (s j)) ⟶ Ψ.obj (fun j ↦ S j (s j)))
    {X : ∀ j, C j} {K : J → Type*} [∀ j, Fintype (K j)] (f : ∀ j, K j → ι j)
    (p : ∀ j k, X j ⟶ S j (f j k)) (q : ∀ j k, S j (f j k) ⟶ X j)
    (hpq : ∀ j, ∑ k, p j k ≫ q j k = 𝟙 (X j)) :
    ((natTransEquiv Φ Ψ hS).symm η).app X = ∑ m : ∀ j, K j,
      Φ.map (fun j ↦ p j (m j)) ≫ η (fun j ↦ f j (m j)) ≫ Ψ.map (fun j ↦ q j (m j)) :=
  extend_app hS η fun j ↦ ⟨K j, f j, p j, q j, hpq j⟩

variable (Φ Ψ) in
/-- When the split simple families are finite and the morphism modules of `D` are finite, the
module of natural transformations between `R`-multilinear functors is finite. -/
theorem finite_natTrans [Finite J] (hS : ∀ j, IsSplitSimpleFamily R (S j))
    [∀ j, Finite (ι j)] [∀ X Y : D, Module.Finite R (X ⟶ Y)] : Module.Finite R (Φ ⟶ Ψ) :=
  Module.Finite.equiv (natTransEquiv Φ Ψ hS).symm

end TauCeti.IsSplitSimpleFamily

namespace TauCeti.IsSplitSimpleFamily

/-- Natural transformations between linear functors are determined on a split simple family. -/
theorem natTrans_ext {R : Type*} [CommSemiring R] {C : Type*} [Category C]
    [Preadditive C] [Linear R C] [HasFiniteBiproducts C] {ι : Type*} {S : ι → C}
    (hS : IsSplitSimpleFamily R S) {D : Type*} [Category D] [Preadditive D] [Linear R D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [F.Linear R] [G.Linear R] (α β : F ⟶ G)
    (h : ∀ i, α.app (S i) = β.app (S i)) : α = β := by
  have hpi : Functor.whiskerLeft (Pi.eval (fun _ : Unit ↦ C) ()) α =
      Functor.whiskerLeft (Pi.eval (fun _ : Unit ↦ C) ()) β := by
    apply (natTransEquiv _ _ (fun _ : Unit ↦ hS)).injective
    funext s
    -- Restriction evaluates the whiskered transformations at the tuple S ∘ s.
    simpa only [natTransEquiv_apply, Functor.whiskerLeft_app, Pi.eval_obj] using h (s ())
  apply NatTrans.ext
  funext X
  exact congrArg (fun t ↦ t.app (fun _ : Unit ↦ X)) hpi

end TauCeti.IsSplitSimpleFamily
