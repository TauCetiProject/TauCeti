/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.Representable

public import TauCeti.Algebra.Category.Grp.Adjunctions

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory

/-!
# The calculus of dense subfunctors

Let `C` be a category and `F : C ⥤ AddCommGrpCat` a coefficient functor. A subfunctor `U` of
`Y : C ⥤ Type w` is dense for `F` (`CategoryTheory.Subfunctor.IsDenseFor`) if, over every map
`y : R ⟶ Y` from a corepresentable functor, the inclusion `ℤ[y⁻¹ U] ⟶ ℤ[R]` induces bijections on
`Extⁿ(-, F)`. This file shows that density is a local-to-global condition: the inclusion
`ℤ[U] ⟶ ℤ[Y]` itself is then an equivalence for `F`, and density is stable under the usual
operations.

## Main results

* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor`: the inclusion of a dense subfunctor induces
  bijections `Extⁿ(ℤ[Y], F) ≃ Extⁿ(ℤ[U], F)` for all `n`.
* `CategoryTheory.Subfunctor.IsDenseFor.preimage`, `CategoryTheory.Subfunctor.IsDenseFor.mono`,
  `CategoryTheory.Subfunctor.IsDenseFor.inf`: density is preserved by preimages, by enlarging the
  subfunctor and by finite intersections.
* `CategoryTheory.Subfunctor.IsDenseFor.trans`: if `V` is dense in `Y` and `U ∩ V` is dense in `V`,
  then `U` is dense in `Y`.
* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_of_fromPreimage`: if `W ⊆ Y` is dense and
  `u : X ⟶ Y` restricts to an equivalence `u⁻¹ W ⟶ W`, then `u` is an equivalence.
* `CategoryTheory.isExtEquivFor_whiskerRight_free_iff_of_range_eq`: a monomorphism `g : E ⟶ Y` is
  an equivalence on free abelian functors exactly when the inclusion of its range is.

The local-to-global statement is proved by dévissage in each degree. For a section `s ∈ N(c)` of a
functor `N : C ⥤ AddCommGrpCat`, the maps `f : c ⟶ d` with `N(f)(s) = 0` form a subfunctor of the
corepresentable functor of `c` (`CategoryTheory.Functor.annihilatorSubfunctor`). If the annihilator
of every section of `N` is dense below degree `n`, then `Extᵏ(N, F)` vanishes for `k < n`: cover
`N` by the relative free functors `ℤ[h_c] / ℤ[Ann s]` and pass to the kernel of the cover. Density
below degree `n` is stable under enlarging and under finite intersections once the
local-to-global statement holds below degree `n`, and the two statements are proved together by
induction on `n`.

## References

* [ShortProof]: `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Etale/DenseSubfunctors.lean` (declarations
  `New.Variety.IsCohomDense.isCohomEquiv`, `New.Variety.IsCohomDense.preimage`,
  `New.Variety.IsCohomDense.of_top_le`, `New.Variety.IsCohomDense.trans`,
  `New.Variety.IsCohomDense.mono`, `New.Variety.IsCohomDense.of_preimage_le`,
  `New.Variety.IsCohomDense.inf`, `New.Variety.isCohomEquiv_iff_range`,
  `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`); Apache 2.0, descended from `grh-lean`
  (https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC. The statements are adapted
  to Mathlib's Ext groups and corepresentable functors. The source deduces
  `New.Variety.IsCohomDense.isCohomEquiv` from Čech descent; here it is proved by the dévissage
  described above instead.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

section Range

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}}

/-- A monomorphism `g : E ⟶ Y` with range `U` induces an equivalence `ℤ[E] ⟶ ℤ[Y]` for `F` exactly
when the inclusion `ℤ[U] ⟶ ℤ[Y]` does. -/
lemma isExtEquivFor_whiskerRight_free_iff_of_range_eq {E Y : C ⥤ Type w} (g : E ⟶ Y) [Mono g]
    {U : Subfunctor Y} (h : Subfunctor.range g = U) :
    IsExtEquivFor.{t} F (Functor.whiskerRight g AddCommGrpCat.free) ↔
      IsExtEquivFor.{t} F (Functor.whiskerRight U.ι AddCommGrpCat.free) := by
  rw [← Subfunctor.isoOfRangeEq_hom_ι g h, Functor.whiskerRight_comp]
  exact (isExtEquivFor_of_isIso _).comp_iff_right _

omit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] in
/-- The range of the inclusion `A ⟶ B` of two subfunctors of `Y` is the preimage of `A` in `B`. -/
lemma Subfunctor.range_homOfLe {Y : C ⥤ Type w} {A B : Subfunctor Y} (h : A ≤ B) :
    Subfunctor.range (Subfunctor.homOfLe h) = A.preimage B.ι := by
  ext d x
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  subst ha
  exact a.prop

end Range

/-! ### Annihilators of sections -/

section Annihilator

variable {C : Type u} [Category.{v} C]

/-- For a section `s ∈ N(c)` of `N : C ⥤ AddCommGrpCat`, the subfunctor of the corepresentable
functor of `c` consisting of the maps `f : c ⟶ d` with `N(f)(s) = 0`. -/
def Functor.annihilatorSubfunctor (N : C ⥤ AddCommGrpCat.{max u v w}) {c : C} (s : N.obj c) :
    Subfunctor (uliftCoyoneda.{max u w}.obj (Opposite.op c)) where
  obj d := {f | N.map f.down s = 0}
  map {d d'} g f hf := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hf ⊢
    -- the corepresentable functor sends `f` to `f ≫ g`
    rw [show ((uliftCoyoneda.{max u w}.obj (Opposite.op c)).map g f).down = f.down ≫ g from rfl,
      Functor.map_comp, ConcreteCategory.comp_apply, hf, _root_.map_zero]

/-- Membership in `N.annihilatorSubfunctor s`. -/
@[simp]
lemma Functor.mem_annihilatorSubfunctor_iff (N : C ⥤ AddCommGrpCat.{max u v w}) {c : C}
    (s : N.obj c) {d : C} (f : (uliftCoyoneda.{max u w}.obj (Opposite.op c)).obj d) :
    f ∈ (N.annihilatorSubfunctor s).obj d ↔ N.map f.down s = 0 :=
  Iff.rfl

/-- The annihilator of a sum contains the intersection of the annihilators. -/
lemma Functor.inf_le_annihilatorSubfunctor_add (N : C ⥤ AddCommGrpCat.{max u v w}) {c : C}
    (s s' : N.obj c) :
    N.annihilatorSubfunctor s ⊓ N.annihilatorSubfunctor s' ≤ N.annihilatorSubfunctor (s + s') :=
  fun _ f hf ↦ by
    rw [mem_annihilatorSubfunctor_iff, _root_.map_add, hf.1, hf.2, add_zero]

/-- A section and its negative have the same annihilator. -/
@[simp]
lemma Functor.annihilatorSubfunctor_neg (N : C ⥤ AddCommGrpCat.{max u v w}) {c : C}
    (s : N.obj c) : N.annihilatorSubfunctor (-s) = N.annihilatorSubfunctor s := by
  ext d f
  simp only [mem_annihilatorSubfunctor_iff, _root_.map_neg, neg_eq_zero]

/-- A map `p : N ⟶ N'` can only enlarge annihilators. -/
lemma Functor.annihilatorSubfunctor_le_app {N N' : C ⥤ AddCommGrpCat.{max u v w}} (p : N ⟶ N')
    {c : C} (s : N.obj c) :
    N.annihilatorSubfunctor s ≤ N'.annihilatorSubfunctor (p.app c s) := fun d f hf ↦ by
  simp only [mem_annihilatorSubfunctor_iff] at hf ⊢
  rw [← NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

/-- A monomorphism `p : N ⟶ N'` preserves annihilators. -/
lemma Functor.annihilatorSubfunctor_app_of_mono {N N' : C ⥤ AddCommGrpCat.{max u v w}}
    (p : N ⟶ N') [Mono p] {c : C} (s : N.obj c) :
    N'.annihilatorSubfunctor (p.app c s) = N.annihilatorSubfunctor s := by
  refine le_antisymm (fun d f hf ↦ ?_) (annihilatorSubfunctor_le_app p s)
  simp only [mem_annihilatorSubfunctor_iff] at hf ⊢
  refine (AddCommGrpCat.mono_iff_injective (p.app d)).mp inferInstance ?_
  rw [NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

end Annihilator

/-- In the relative free abelian functor `ℤ[Y] / ℤ[U]`, the class of a point of `U` vanishes. -/
lemma Subfunctor.cokernel_π_free_app_freeMk_of_mem {C : Type u} [Category.{v} C]
    {Y : C ⥤ Type w} (U : Subfunctor Y) {d : C} {y : Y.obj d} (hy : y ∈ U.obj d) :
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
      (AddCommGrpCat.freeMk y) = 0 := by
  have hcond := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨y, hy⟩))
    (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
    Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond
  rw [AddCommGrpCat.free_map_apply] at hcond
  simpa only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using hcond

/-- An element in the image of a homomorphism `φ` out of a free abelian group lies in the subgroup
generated by the images of the generators. -/
lemma AddCommGrpCat.mem_closure_range_freeMk {X : Type w} {A : AddCommGrpCat.{w}}
    (φ : AddCommGrpCat.free.obj X ⟶ A) (z : AddCommGrpCat.free.obj X) :
    φ z ∈ AddSubgroup.closure (Set.range fun x ↦ φ (AddCommGrpCat.freeMk x)) := by
  -- the quotient by the subgroup kills every generator, hence everything
  have h : φ ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.closure
      (Set.range fun x ↦ φ (AddCommGrpCat.freeMk x)))) = 0 :=
    AddCommGrpCat.free_hom_ext fun x ↦ by
      rw [ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, rfl⟩)
  exact (QuotientAddGroup.eq_zero_iff _).1 (congrArg (fun g ↦ g.hom z) h)

/-- In `ℤ[Y] / ℤ[U]`, the class of a point `y ∈ Y(d)` is killed by every map `g : d ⟶ e` that moves
`y` into `U`. -/
lemma Subfunctor.preimage_le_annihilatorSubfunctor_cokernel {C : Type u} [Category.{v} C]
    {Y : C ⥤ Type (max u v w)} (U : Subfunctor Y) {d : C} (y : Y.obj d) :
    U.preimage (uliftCoyonedaEquiv.{max u w}.symm y) ≤
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).annihilatorSubfunctor
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
          (AddCommGrpCat.freeMk y)) := fun e g hg ↦ by
  rw [Functor.mem_annihilatorSubfunctor_iff, ← NatTrans.naturality_apply, Functor.comp_map,
    AddCommGrpCat.free_map_apply]
  exact U.cokernel_π_free_app_freeMk_of_mem hg

/-! ### Density below a degree -/

section Truncated

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜]

/-- Pull-back along `α` is injective below degree `n` and surjective below degree `n - 1`. -/
private def BijBelow (G : 𝒜) (n : ℕ) {X X' : 𝒜} (α : X' ⟶ X) : Prop :=
  (∀ k < n, Function.Injective ((Ext.mk₀ α).precomp G (zero_add k))) ∧
    ∀ k, k + 1 < n → Function.Surjective ((Ext.mk₀ α).precomp G (zero_add k))

variable {G : 𝒜} {n : ℕ} {X X' X'' : 𝒜}

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, `Extᵏ(X₃, G)` vanishes for `k < n`
exactly when pull-back along `X₁ ⟶ X₂` is injective below `n` and surjective below `n - 1`. -/
private lemma subsingleton_ext_iff_bijBelow {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    (∀ k < n, Subsingleton (Ext.{t} S.X₃ G k)) ↔ BijBelow G n S.f := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun k hk x ↦ ?_⟩, fun h k hk ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS G x hx
    rw [@Subsingleton.elim _ (h k hk) z 0, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS G x (add_comm 1 k)
      (@Subsingleton.elim _ (h (k + 1) hk) _ _)
  · -- pull-back along `S.g` is injective, and its composite with pull-back along `S.f` is zero
    have hinj := hS.precomp_mk₀_g_injective G (n := k) fun m hm ↦ h.2 m (by lia)
    refine ⟨fun x x' ↦ hinj (h.1 k hk ?_)⟩
    simp [Ext.mk₀_comp_mk₀_assoc, S.zero]

/-- An equivalence for `G` is in particular injective and surjective below every degree. -/
private lemma IsExtEquivFor.bijBelow {α : X' ⟶ X} (h : IsExtEquivFor G α) : BijBelow G n α :=
  ⟨fun k _ ↦ (h.bijective k).1, fun k _ ↦ (h.bijective k).2⟩

/-- `BijBelow` is stable under composition. -/
private lemma BijBelow.comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : BijBelow G n α')
    (h : BijBelow G n α) : BijBelow G n (α' ≫ α) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> rw [Ext.precomp_mk₀_comp]
  exacts [(h'.1 k hk).comp (h.1 k hk), (h'.2 k hk).comp (h.2 k hk)]

/-- Right cancellation for `BijBelow`. -/
private lemma BijBelow.of_comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : BijBelow G n α')
    (h : BijBelow G n (α' ≫ α)) : BijBelow G n α := by
  have hc := Ext.precomp_mk₀_comp G α' α
  refine ⟨fun k hk ↦ ?_, fun k hk x ↦ ?_⟩
  · have hinj := h.1 k hk
    rw [hc k] at hinj
    exact hinj.of_comp
  · -- correct a preimage of the pull-back of `x` along the composite by the injectivity of `α'`
    obtain ⟨z, hz⟩ := h.2 k hk ((Ext.mk₀ α').precomp G (zero_add k) x)
    refine ⟨z, h'.1 k (by lia) ?_⟩
    rw [← hz, hc k, Function.comp_apply]

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w})

/-- A subfunctor `U` of `Y` is *dense for `F` below degree `n`* if over every map `y : R ⟶ Y` from a
corepresentable functor the relative cohomology `Extᵏ(ℤ[R] / ℤ[y⁻¹ U], F)` vanishes for `k < n`. -/
private def DenseBelow (n : ℕ) {Y : C ⥤ Type w} (U : Subfunctor Y) : Prop :=
  ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y), ∀ k < n,
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free)) F k)

variable {F}

/-- Density is density below every degree. -/
private lemma isDenseFor_iff_forall_denseBelow {Y : C ⥤ Type w} (U : Subfunctor Y) :
    U.IsDenseFor.{t} F ↔ ∀ n, DenseBelow F n U := by
  rw [Subfunctor.isDenseFor_iff_forall_subsingleton_ext]
  exact ⟨fun h n R _ y k _ ↦ h y k, fun h R _ y k ↦ h (k + 1) y k k.lt_succ_self⟩

/-- Density below `n` passes to preimages. -/
private lemma DenseBelow.preimage {E Y : C ⥤ Type w} {U : Subfunctor Y} (h : DenseBelow F n U)
    (p : E ⟶ Y) : DenseBelow F n (U.preimage p) :=
  -- `(U.preimage p).preimage y` and `U.preimage (y ≫ p)` agree by definition
  fun _ _ y ↦ h (y ≫ p)

/-- Density below `n` implies density below any smaller degree. -/
private lemma DenseBelow.of_le {m : ℕ} {Y : C ⥤ Type w} {U : Subfunctor Y} (h : DenseBelow F n U)
    (hm : m ≤ n) : DenseBelow F m U :=
  fun _ _ y k hk ↦ h y k (by lia)

/-- The whole functor is dense below every degree. -/
private lemma denseBelow_top (Y : C ⥤ Type w) : DenseBelow F n (⊤ : Subfunctor Y) :=
  (isDenseFor_iff_forall_denseBelow _).1 (Subfunctor.isDenseFor_top Y) n

/-- Over a corepresentable point, density below `n` makes the inclusion `BijBelow`. -/
private lemma DenseBelow.bijBelow_preimage {Y : C ⥤ Type w} {U : Subfunctor Y}
    (h : DenseBelow F n U) {R : C ⥤ Type w} [R.IsCorepresentable] (y : R ⟶ Y) :
    BijBelow F n (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free) :=
  (subsingleton_ext_iff_bijBelow (U.preimage y).shortExact_free).1 (h y)

end Truncated

/-! ### The local-to-global statement -/

section LocalToGlobal

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {n : ℕ}

/-- The local-to-global statement for density below `n`: if `U` is dense below `n`, then the
relative cohomology `Extᵏ(ℤ[Y] / ℤ[U], F)` vanishes for `k < n`. -/
private def LocalToGlobal (F : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Prop :=
  ∀ ⦃Y : C ⥤ Type (max u v w)⦄ (U : Subfunctor Y), DenseBelow F n U → ∀ k < n,
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) F k)

/-- Given the local-to-global statement below `n`, the inclusion `A ⟶ B` of subfunctors is
`BijBelow` when `A` is dense below `n` in `B`. -/
private lemma LocalToGlobal.bijBelow_homOfLe (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {A B : Subfunctor Y} (h : A ≤ B)
    (hd : DenseBelow F n (A.preimage B.ι)) :
    BijBelow F n (Functor.whiskerRight (Subfunctor.homOfLe h) AddCommGrpCat.free) := by
  have hι := (subsingleton_ext_iff_bijBelow (A.preimage B.ι).shortExact_free).1 (hL _ hd)
  rw [← Subfunctor.isoOfRangeEq_hom_ι _ (Subfunctor.range_homOfLe h), Functor.whiskerRight_comp]
  exact (isExtEquivFor_of_isIso _).bijBelow.comp hι

/-- Given the local-to-global statement below `n`, density below `n` passes to larger
subfunctors. -/
private lemma LocalToGlobal.denseBelow_mono (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {U W : Subfunctor Y} (hU : DenseBelow F n U) (hUW : U ≤ W) :
    DenseBelow F n W := fun R _ y ↦ by
  have h_le : U.preimage y ≤ W.preimage y := fun d x hx ↦ hUW d hx
  refine (subsingleton_ext_iff_bijBelow (W.preimage y).shortExact_free).2 ?_
  refine (hL.bijBelow_homOfLe h_le ((hU.preimage y).preimage _)).of_comp ?_
  rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  exact hU.bijBelow_preimage y

/-- Given the local-to-global statement below `n`, density below `n` passes to intersections. -/
private lemma LocalToGlobal.denseBelow_inf (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {U V : Subfunctor Y} (hU : DenseBelow F n U)
    (hV : DenseBelow F n V) : DenseBelow F n (U ⊓ V) := fun R _ y ↦ by
  refine (subsingleton_ext_iff_bijBelow ((U ⊓ V).preimage y).shortExact_free).2 ?_
  have h_le : (U ⊓ V).preimage y ≤ U.preimage y := fun d x hx ↦ hx.1
  -- inside `y⁻¹ U`, the intersection is the preimage of `y⁻¹ V`
  have h_pre : ((U ⊓ V).preimage y).preimage (U.preimage y).ι =
      ((V.preimage y).preimage (U.preimage y).ι) := by
    ext d x
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.prop, hx⟩⟩
  have hd : DenseBelow F n (((U ⊓ V).preimage y).preimage (U.preimage y).ι) := by
    rw [h_pre]
    exact (hV.preimage y).preimage _
  have hβ := hL.bijBelow_homOfLe h_le hd
  have h := hβ.comp (hU.bijBelow_preimage y)
  rwa [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι] at h

/-- The corepresentable functor of `c` used to cover functors. -/
private abbrev coyo (c : C) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op c)

/-- The corepresentation of `coyo c` by `c`. -/
private noncomputable abbrev coyoRepr (c : C) : (coyo.{w} c).CorepresentableBy c :=
  Functor.corepresentableByUliftFunctorEquiv.symm
    (Functor.CorepresentableBy.coyoneda (Opposite.op c))

/-- Given the local-to-global statement below `n`, the sections of `N` at `d` whose annihilator is
dense below `n` form a subgroup. -/
private def denseAnnihilatorSubgroup (hL : LocalToGlobal.{t} F n)
    (N : C ⥤ AddCommGrpCat.{max u v w}) (d : C) : AddSubgroup (N.obj d) where
  carrier := {s | DenseBelow F n (N.annihilatorSubfunctor s)}
  zero_mem' := hL.denseBelow_mono (denseBelow_top _) fun _ _ _ ↦ _root_.map_zero _
  add_mem' ha hb :=
    hL.denseBelow_mono (hL.denseBelow_inf ha hb) (Functor.inf_le_annihilatorSubfunctor_add _ _ _)
  neg_mem' ha := hL.denseBelow_mono ha (Functor.annihilatorSubfunctor_neg _ _).ge

/-- If the annihilators of all sections of each `N j` are dense below `n`, the same holds for the
coproduct, given the local-to-global statement below `n`. -/
private lemma denseBelow_annihilatorSubfunctor_sigma (hL : LocalToGlobal.{t} F n)
    {J : Type (max u v w)} (N : J → C ⥤ AddCommGrpCat.{max u v w})
    (hN : ∀ j d (s : (N j).obj d), DenseBelow F n ((N j).annihilatorSubfunctor s)) (d : C)
    (s : (∐ N).obj d) : DenseBelow F n ((∐ N).annihilatorSubfunctor s) := by
  -- the sections with annihilator dense below `n` form a subgroup containing every summand
  let S := denseAnnihilatorSubgroup hL (∐ N) d
  have hcolim := isColimitOfPreserves ((evaluation C AddCommGrpCat.{max u v w}).obj d)
    (colimit.isColimit (Discrete.functor N))
  have h_mk : AddCommGrpCat.ofHom (QuotientAddGroup.mk' S) = 0 := by
    refine hcolim.hom_ext fun ⟨j⟩ ↦ ?_
    ext x
    simp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply, AddCommGrpCat.hom_ofHom, comp_zero]
    exact (QuotientAddGroup.eq_zero_iff _).2
      (hL.denseBelow_mono (hN j d x) (Functor.annihilatorSubfunctor_le_app (Sigma.ι N j) x))
  exact (QuotientAddGroup.eq_zero_iff s).1 (congrArg (fun g ↦ g.hom s) h_mk)

/-- If `U` is dense below `n`, the annihilator of every section of `ℤ[h_c] / ℤ[U]` is dense below
`n`, given the local-to-global statement below `n`. -/
private lemma denseBelow_annihilatorSubfunctor_cokernel (hL : LocalToGlobal.{t} F n)
    {c : C} {U : Subfunctor (coyo.{w} c)} (hU : DenseBelow F n U) (d : C)
    (s : (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).obj d) :
    DenseBelow F n ((cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).annihilatorSubfunctor
      s) := by
  let Q := cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)
  let π : coyo.{w} c ⋙ AddCommGrpCat.free ⟶ Q := cokernel.π _
  let S := denseAnnihilatorSubgroup hL Q d
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (π.app d)).1 inferInstance s
  refine (AddSubgroup.closure_le (K := S)).2 ?_ (AddCommGrpCat.mem_closure_range_freeMk _ z)
  rintro _ ⟨f, rfl⟩
  exact hL.denseBelow_mono (hU.preimage _) (U.preimage_le_annihilatorSubfunctor_cokernel f)

/-- **The covering step.** Assume the local-to-global statement below `n`, and that every functor
whose sections have annihilators dense below `n` has no cohomology below `n`. Let `N` be generated
by sections `s j ∈ N(c j)` killed by subfunctors `U j` that are dense below `n + 1`. Then
`Extᵏ(N, F)` vanishes for `k ≤ n`. -/
private lemma subsingleton_ext_of_cover (hL : LocalToGlobal.{t} F n)
    (hA : ∀ N : C ⥤ AddCommGrpCat.{max u v w},
      (∀ d (s : N.obj d), DenseBelow F n (N.annihilatorSubfunctor s)) →
      ∀ k < n, Subsingleton (Ext.{t} N F k))
    {N : C ⥤ AddCommGrpCat.{max u v w}} {J : Type (max u v w)} (c : J → C)
    (s : ∀ j, N.obj (c j)) (U : ∀ j, Subfunctor (coyo.{w} (c j)))
    (hU : ∀ j, DenseBelow F (n + 1) (U j)) (hUs : ∀ j, U j ≤ N.annihilatorSubfunctor (s j))
    (hgen : ∀ d (x : N.obj d),
      x ∈ AddSubgroup.closure {y | ∃ j, ∃ f : c j ⟶ d, N.map f (s j) = y}) :
    ∀ k < n + 1, Subsingleton (Ext.{t} N F k) := by
  let Q (j : J) := cokernel (Functor.whiskerRight (U j).ι AddCommGrpCat.free)
  -- the map `ℤ[h_{c j}] / ℤ[U j] ⟶ N` sending the class of `𝟙` to `s j`
  let q (j : J) : Q j ⟶ N :=
    cokernel.desc _ (((coyoRepr.{w} (c j)).freeHomAddEquiv N).symm (s j)) <| by
      refine AddCommGrpCat.free_natTrans_ext fun d f ↦ ?_
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
        Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply]
      rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.freeMk_eq_of,
        (coyoRepr.{w} (c j)).freeHomAddEquiv_symm_apply_app_of]
      exact hUs j d f.prop
  let p : (∐ Q) ⟶ N := Sigma.desc q
  have hp_app (d : C) : Epi (p.app d) := by
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ ?_
    refine (AddSubgroup.closure_le (K := (p.app d).hom.range)).2 ?_ (hgen d x)
    rintro _ ⟨j, f, rfl⟩
    let π : coyo.{w} (c j) ⋙ AddCommGrpCat.free ⟶ Q j := cokernel.π _
    refine ⟨(Sigma.ι Q j).app d (π.app d (AddCommGrpCat.freeMk ⟨f⟩)), ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc,
      ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, cokernel.π_desc, AddCommGrpCat.freeMk_eq_of,
      (coyoRepr.{w} (c j)).freeHomAddEquiv_symm_apply_app_of]
    rfl
  have hp : Epi p := NatTrans.epi_of_epi_app p
  have hQ (k : ℕ) (hk : k < n + 1) (j : J) : Subsingleton (Ext.{t} (Q j) F k) := by
    -- `(U j).preimage (𝟙 _)` is `U j` by definition
    exact hU j (𝟙 _) k hk
  have hK : ∀ k < n, Subsingleton (Ext.{t} (kernel p) F k) := by
    refine hA _ fun d s ↦ ?_
    rw [← Functor.annihilatorSubfunctor_app_of_mono (kernel.ι p)]
    exact denseBelow_annihilatorSubfunctor_sigma hL Q
      (fun j ↦ denseBelow_annihilatorSubfunctor_cokernel hL ((hU j).of_le n.le_succ)) d _
  intro k hk
  have := hQ k hk
  have hP : Subsingleton (Ext.{t} (∐ Q) F k) :=
    (Ext.coproductAddEquiv (colimit.isColimit (Discrete.functor Q)) F k).injective.subsingleton
  have hinj := (TauCeti.kernelSequence_shortExact p).precomp_mk₀_g_injective F (n := k)
    fun m hm y ↦ ⟨0, @Subsingleton.elim _ (hK m (by lia)) _ _⟩
  have : Subsingleton (Ext.{t} (ShortComplex.kernelSequence p).X₂ F k) := hP
  exact hinj.subsingleton

/-- The local-to-global statement and the vanishing for functors with dense annihilators, proved
together by induction on the degree. -/
private lemma localToGlobal_and_subsingleton_ext (n : ℕ) :
    LocalToGlobal.{t} F n ∧ ∀ N : C ⥤ AddCommGrpCat.{max u v w},
      (∀ d (s : N.obj d), DenseBelow F n (N.annihilatorSubfunctor s)) →
      ∀ k < n, Subsingleton (Ext.{t} N F k) := by
  induction n with
  | zero => exact ⟨fun _ _ _ k hk ↦ absurd hk k.not_lt_zero, fun _ _ k hk ↦ absurd hk k.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨hL, hA⟩ := ih
    refine ⟨fun Y U hU ↦ ?_, fun N hN ↦ ?_⟩
    · -- cover `ℤ[Y] / ℤ[U]` by the classes of the points of `Y`
      let π : Y ⋙ AddCommGrpCat.free ⟶ cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
        cokernel.π _
      refine subsingleton_ext_of_cover hL hA (J := Σ d, Y.obj d) (fun y ↦ y.1)
        (fun y ↦ π.app y.1 (AddCommGrpCat.freeMk y.2))
        (fun y ↦ U.preimage (uliftCoyonedaEquiv.symm y.2)) (fun y ↦ hU.preimage _)
        (fun y ↦ U.preimage_le_annihilatorSubfunctor_cokernel y.2) fun d x ↦ ?_
      obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (π.app d)).1 inferInstance x
      refine AddSubgroup.closure_mono ?_ (AddCommGrpCat.mem_closure_range_freeMk _ z)
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨d, y⟩, 𝟙 d, by simp⟩
    · -- cover `N` by the classes of all its sections
      exact subsingleton_ext_of_cover hL hA (J := Σ d, N.obj d) (fun s ↦ s.1) (fun s ↦ s.2)
        (fun s ↦ N.annihilatorSubfunctor s.2) (fun s ↦ hN _ _) (fun _ ↦ le_rfl)
        fun d x ↦ AddSubgroup.subset_closure ⟨⟨d, x⟩, 𝟙 d, by simp⟩

/-- **Local-to-global for density.** If the subfunctor `U` of `Y` is dense for `F`, then the
inclusion `ℤ[U] ⟶ ℤ[Y]` induces bijections `Extⁿ(ℤ[Y], F) ≃ Extⁿ(ℤ[U], F)` for all `n`. -/
theorem Subfunctor.IsDenseFor.isExtEquivFor {Y : C ⥤ Type (max u v w)} {U : Subfunctor Y}
    (h : U.IsDenseFor.{t} F) : IsExtEquivFor.{t} F (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  (isExtEquivFor_iff_of_shortExact U.shortExact_free).2 fun k ↦
    (localToGlobal_and_subsingleton_ext (k + 1)).1 U
      ((isDenseFor_iff_forall_denseBelow U).1 h _) k k.lt_succ_self

end LocalToGlobal

/-! ### The calculus of dense subfunctors -/

namespace Subfunctor

section Calculus

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}}

/-- The preimage of a dense subfunctor `U` of `Y` under any map `p : E ⟶ Y` is dense in `E`. -/
lemma IsDenseFor.preimage {E Y : C ⥤ Type w} {U : Subfunctor Y} (h : U.IsDenseFor.{t} F)
    (p : E ⟶ Y) : (U.preimage p).IsDenseFor.{t} F :=
  (isDenseFor_iff_forall_denseBelow _).2 fun n ↦
    ((isDenseFor_iff_forall_denseBelow U).1 h n).preimage p

/-- A subfunctor `U` of `Y` is dense for `F` exactly when, over every map `y : R ⟶ Y` from a
corepresentable functor, the inclusion `ℤ[y⁻¹ U] ⟶ ℤ[R]` is an equivalence for `F`. -/
lemma isDenseFor_iff_forall_isExtEquivFor {Y : C ⥤ Type w} (U : Subfunctor Y) :
    U.IsDenseFor.{t} F ↔ ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y),
      IsExtEquivFor.{t} F (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free) := by
  rw [isDenseFor_iff_forall_subsingleton_ext]
  exact forall_congr' fun R ↦ forall_congr' fun _ ↦ forall_congr' fun y ↦
    (isExtEquivFor_iff_of_shortExact (U.preimage y).shortExact_free).symm

/-- A subfunctor containing the whole functor is dense. -/
lemma isDenseFor_of_top_le {Y : C ⥤ Type w} {U : Subfunctor Y} (h : ⊤ ≤ U) :
    U.IsDenseFor.{t} F := by
  obtain rfl : U = ⊤ := top_unique h
  exact isDenseFor_top Y

end Calculus

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {Y : C ⥤ Type (max u v w)}

/-- A subfunctor containing a dense subfunctor is dense. -/
lemma IsDenseFor.mono {U V : Subfunctor Y} (h : U.IsDenseFor.{t} F) (hUV : U ≤ V) :
    V.IsDenseFor.{t} F :=
  (isDenseFor_iff_forall_denseBelow _).2 fun n ↦
    (localToGlobal_and_subsingleton_ext n).1.denseBelow_mono
      ((isDenseFor_iff_forall_denseBelow U).1 h n) hUV

/-- The intersection of two dense subfunctors is dense. -/
lemma IsDenseFor.inf {U V : Subfunctor Y} (hU : U.IsDenseFor.{t} F) (hV : V.IsDenseFor.{t} F) :
    (U ⊓ V).IsDenseFor.{t} F :=
  (isDenseFor_iff_forall_denseBelow _).2 fun n ↦
    (localToGlobal_and_subsingleton_ext n).1.denseBelow_inf
      ((isDenseFor_iff_forall_denseBelow U).1 hU n) ((isDenseFor_iff_forall_denseBelow V).1 hV n)

/-- A subfunctor of `E` containing the preimage of a dense subfunctor under `p : E ⟶ Y` is
dense. -/
lemma IsDenseFor.of_preimage_le {E : C ⥤ Type (max u v w)} {U : Subfunctor Y}
    (h : U.IsDenseFor.{t} F) (p : E ⟶ Y) {W : Subfunctor E} (hW : U.preimage p ≤ W) :
    W.IsDenseFor.{t} F :=
  (h.preimage p).mono hW

/-- If `A ≤ B` are subfunctors of `Y` and `A` is dense in `B`, the inclusion `ℤ[A] ⟶ ℤ[B]` is an
equivalence for `F`. -/
lemma IsDenseFor.isExtEquivFor_homOfLe {A B : Subfunctor Y} (hAB : A ≤ B)
    (h : (A.preimage B.ι).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (Functor.whiskerRight (homOfLe hAB) AddCommGrpCat.free) :=
  (isExtEquivFor_whiskerRight_free_iff_of_range_eq _ (range_homOfLe hAB)).2 h.isExtEquivFor

/-- If `V` is dense in `Y` and the preimage of `U` in `V` is dense in `V`, then `U` is dense in
`Y`. -/
lemma IsDenseFor.trans {U V : Subfunctor Y} (h : V.IsDenseFor.{t} F)
    (k : (U.preimage V.ι).IsDenseFor.{t} F) : U.IsDenseFor.{t} F := by
  refine (isDenseFor_iff_forall_isExtEquivFor U).2 fun R _ y ↦ ?_
  -- compare `y⁻¹ U` and `y⁻¹ V` through `y⁻¹ U ⊓ y⁻¹ V`
  have h_left : (U.preimage y ⊓ V.preimage y).preimage (U.preimage y).ι =
      (V.preimage y).preimage (U.preimage y).ι := by
    ext d x
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.prop, hx⟩⟩
  have h_right : (U.preimage y ⊓ V.preimage y).preimage (V.preimage y).ι =
      (U.preimage V.ι).preimage (V.fromPreimage y) := by
    ext d x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.prop⟩⟩
  -- `y⁻¹ U ⊓ y⁻¹ V ⟶ y⁻¹ V ⟶ R` is an equivalence
  have h_dense_right := k.preimage (V.fromPreimage y)
  rw [← h_right] at h_dense_right
  have h_inf := (IsDenseFor.isExtEquivFor_homOfLe inf_le_right h_dense_right).comp
    ((isDenseFor_iff_forall_isExtEquivFor V).1 h y)
  rw [← Functor.whiskerRight_comp, homOfLe_ι] at h_inf
  -- and so is `y⁻¹ U ⊓ y⁻¹ V ⟶ y⁻¹ U`, hence `y⁻¹ U ⟶ R` is one
  have h_dense := h.preimage ((U.preimage y).ι ≫ y)
  rw [preimage_comp, ← h_left] at h_dense
  have h_left_eqv := IsDenseFor.isExtEquivFor_homOfLe inf_le_left h_dense
  refine (h_left_eqv.comp_iff_right _).1 ?_
  rwa [← Functor.whiskerRight_comp, homOfLe_ι]

/-- Let `W` be dense in `Y`. If `u : X ⟶ Y` restricts to an equivalence `u⁻¹ W ⟶ W`, then `u` is
an equivalence for `F`. -/
lemma IsDenseFor.isExtEquivFor_of_fromPreimage {X : C ⥤ Type (max u v w)} {W : Subfunctor Y}
    {u : X ⟶ Y} (hd : W.IsDenseFor.{t} F)
    (h : IsExtEquivFor.{t} F (Functor.whiskerRight (W.fromPreimage u) AddCommGrpCat.free)) :
    IsExtEquivFor.{t} F (Functor.whiskerRight u AddCommGrpCat.free) := by
  -- in the square from `u⁻¹ W` to `Y`, both ways around through `W` and through `X` agree
  have h_square : IsExtEquivFor.{t} F
      (Functor.whiskerRight (W.preimage u).ι AddCommGrpCat.free ≫
        Functor.whiskerRight u AddCommGrpCat.free) := by
    rw [← Functor.whiskerRight_comp, ← W.fromPreimage_ι, Functor.whiskerRight_comp]
    exact h.comp hd.isExtEquivFor
  exact ((hd.preimage u).isExtEquivFor.comp_iff_right _).1 h_square

end Subfunctor

end CategoryTheory
