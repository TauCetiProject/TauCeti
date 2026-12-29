/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory

/-!
# The calculus of dense subfunctors

Let `C` be a category and `F : C ⥤ AddCommGrpCat` a coefficient functor. A subfunctor `U` of
`Y : C ⥤ Type w` is dense for `F` (`CategoryTheory.Subfunctor.IsDenseFor`) if, over every map
`y : R ⟶ Y` from a corepresentable functor, the inclusion `ℤ[y⁻¹ U] ⟶ ℤ[R]` induces bijections on
`Extⁿ(-, F)`. This file shows that density is a local-to-global condition: the inclusion
`ℤ[U] ⟶ ℤ[Y]` itself is then an equivalence for `F`, and density is stable under the usual
operations.

For `Y : C ⥤ Type w` in any universe, preimages of dense subfunctors are dense.
The local-to-global statement, and the stability results deduced from it (`mono`, `inf`,
`of_preimage_le`, `isExtEquivFor_homOfLe`, `trans` and `isExtEquivFor_of_fromPreimage`), assume
that the functors and `F` take values in a universe containing `C` and its hom-sets,
`Type (max u v w)`: the proof covers functors by coproducts of `ℤ[h_c] / ℤ[Ann s]` indexed by the
sections, and this coproduct must exist in the universe of `F`.

## Main results

* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor`: the inclusion of a dense subfunctor induces
  bijections `Extⁿ(ℤ[Y], F) ≃ Extⁿ(ℤ[U], F)` for all `n`.
* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_whiskerRight_of_range`: so does a map of
  functors injective at every object whose range is dense.
* `CategoryTheory.isExtEquivFor_of_isDenseFor_annihilatorSubfunctor`: a map whose kernel and
  cokernel have only locally zero sections (with annihilators dense for `F`) is an equivalence.
* `CategoryTheory.Subfunctor.IsDenseFor.preimage`, `CategoryTheory.Subfunctor.IsDenseFor.mono`,
  `CategoryTheory.Subfunctor.IsDenseFor.inf`: density is preserved by preimages, by enlarging the
  subfunctor and by finite intersections.
* `CategoryTheory.Subfunctor.IsDenseFor.trans`: if `V` is dense in `Y` and `U ∩ V` is dense in `V`,
  then `U` is dense in `Y`.
* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_of_fromPreimage`: if `W ⊆ Y` is dense and
  `u : X ⟶ Y` restricts to an equivalence `u⁻¹ W ⟶ W`, then `u` is an equivalence.
* `CategoryTheory.Functor.denseAnnihilatorSubgroup`: the sections of `N(c)` whose annihilator is
  dense for `F`, a subgroup of `N(c)`;
  `CategoryTheory.Functor.mem_denseAnnihilatorSubgroup_of_isDenseFor`: a section killed by every
  map that moves a point into a dense subfunctor lies in it.

The local-to-global statement is proved by dévissage in each degree, adapting the annihilator
argument of https://github.com/TauCetiProject/TauCeti/pull/55517. For a section `s ∈ N(c)` of a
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
  `New.Variety.IsCohomDense.trans`,
  `New.Variety.IsCohomDense.mono`, `New.Variety.IsCohomDense.of_preimage_le`,
  `New.Variety.IsCohomDense.inf`, `New.Variety.isCohomEquiv_iff_range`,
  `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`); Apache 2.0, descended from `grh-lean`
  (https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC. The statements are adapted
  to Mathlib's Ext groups and corepresentable functors. The source deduces
  `New.Variety.IsCohomDense.isCohomEquiv` from Čech descent; here it is proved by the dévissage
  described above instead.
* `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/Etale/RelativeChains.lean`: `New.Variety.isCohomEquiv_of_locallyZero`
  is adapted as `CategoryTheory.isExtEquivFor_of_isDenseFor_annihilatorSubfunctor`.
* https://github.com/TauCetiProject/TauCeti/pull/55517 (Zariski excision for relative functor
  cohomology and `IsFiniteLerayHirsch`): the annihilator-subfunctor dévissage of
  `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor` is adapted from its proof of Zariski
  excision, which handles the case of Zariski-local vanishing.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

/-! ### Density below a degree -/

section Truncated

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w})

/-- A subfunctor `U` of `Y` is *dense for `F` below degree `n`* if over every map `y : R ⟶ Y` from a
corepresentable functor the relative cohomology `Extᵏ(ℤ[R] / ℤ[y⁻¹ U], F)` vanishes for `k < n`. -/
private def DenseBelow (n : ℕ) {Y : C ⥤ Type w} (U : Subfunctor Y) : Prop :=
  ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable] (y : R ⟶ Y), ∀ k < n,
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free)) F k)

variable {F} {n : ℕ}

/-- Density is density below every degree. -/
private lemma isDenseFor_iff_forall_denseBelow {Y : C ⥤ Type w} (U : Subfunctor Y) :
    U.IsDenseFor.{t} F ↔ ∀ n, DenseBelow F n U := by
  rw [Subfunctor.isDenseFor_iff_forall_subsingleton_ext]
  exact ⟨fun h n R _ y k _ ↦ h y k, fun h R _ y k ↦ h (k + 1) y k k.lt_succ_self⟩

/-- Density below `n` passes to preimages. -/
private lemma DenseBelow.preimage {E Y : C ⥤ Type w} {U : Subfunctor Y} (h : DenseBelow F n U)
    (p : E ⟶ Y) : DenseBelow F n (U.preimage p) :=
  fun _ _ y k hk ↦ (subsingleton_ext_cokernel_congr (U.preimage_comp y p) k).1 (h (y ≫ p) k hk)

/-- Density below `n` implies density below any smaller degree. -/
private lemma DenseBelow.of_le {m : ℕ} {Y : C ⥤ Type w} {U : Subfunctor Y} (h : DenseBelow F n U)
    (hm : m ≤ n) : DenseBelow F m U :=
  fun _ _ y k hk ↦ h y k (by lia)

/-- The whole functor is dense below every degree. -/
private lemma denseBelow_top (Y : C ⥤ Type w) : DenseBelow F n (⊤ : Subfunctor Y) :=
  (isDenseFor_iff_forall_denseBelow _).1 (Subfunctor.isDenseFor_top Y) n

/-- Over a corepresentable point, density below `n` makes the inclusion an equivalence below `n`. -/
private lemma DenseBelow.isExtEquivForBelow_preimage {Y : C ⥤ Type w} {U : Subfunctor Y}
    (h : DenseBelow F n U) {R : C ⥤ Type w} [R.IsCorepresentable] (y : R ⟶ Y) :
    IsExtEquivForBelow F n (Functor.whiskerRight (U.preimage y).ι AddCommGrpCat.free) :=
  (isExtEquivForBelow_iff_of_shortExact (U.preimage y).shortExact_free).2 (h y)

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

/-- Given the local-to-global statement below `n`, the inclusion `A ⟶ B` of subfunctors is an
equivalence below `n` when `A` is dense below `n` in `B`. -/
private lemma LocalToGlobal.isExtEquivForBelow_homOfLe (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {A B : Subfunctor Y} (h : A ≤ B)
    (hd : DenseBelow F n (A.preimage B.ι)) :
    IsExtEquivForBelow F n (Functor.whiskerRight (Subfunctor.homOfLe h) AddCommGrpCat.free) := by
  have hι := (isExtEquivForBelow_iff_of_shortExact (A.preimage B.ι).shortExact_free).2 (hL _ hd)
  rw [← Subfunctor.isoOfRangeEq_hom_ι _ (Subfunctor.range_homOfLe h), Functor.whiskerRight_comp]
  exact (isExtEquivForBelow_of_isIso _).comp hι

/-- Given the local-to-global statement below `n`, density below `n` passes to larger
subfunctors. -/
private lemma LocalToGlobal.denseBelow_mono (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {U W : Subfunctor Y} (hU : DenseBelow F n U) (hUW : U ≤ W) :
    DenseBelow F n W := fun R _ y ↦ by
  have h_le : U.preimage y ≤ W.preimage y := U.preimage_mono hUW y
  refine (isExtEquivForBelow_iff_of_shortExact (W.preimage y).shortExact_free).1 ?_
  refine ((hL.isExtEquivForBelow_homOfLe h_le ((hU.preimage y).preimage _)).comp_iff_right _).1 ?_
  rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  exact hU.isExtEquivForBelow_preimage y

/-- Given the local-to-global statement below `n`, density below `n` passes to intersections. -/
private lemma LocalToGlobal.denseBelow_inf (hL : LocalToGlobal.{t} F n)
    {Y : C ⥤ Type (max u v w)} {U V : Subfunctor Y} (hU : DenseBelow F n U)
    (hV : DenseBelow F n V) : DenseBelow F n (U ⊓ V) := fun R _ y ↦ by
  refine (isExtEquivForBelow_iff_of_shortExact ((U ⊓ V).preimage y).shortExact_free).1 ?_
  have h_le : (U ⊓ V).preimage y ≤ U.preimage y := (U ⊓ V).preimage_mono inf_le_left y
  -- inside `y⁻¹ U`, the intersection is the preimage of `y⁻¹ V`
  have hd : DenseBelow F n (((U ⊓ V).preimage y).preimage (U.preimage y).ι) := by
    rw [Subfunctor.preimage_inf, Subfunctor.preimage_ι_inf]
    exact (hV.preimage y).preimage _
  have hβ := hL.isExtEquivForBelow_homOfLe h_le hd
  have h := hβ.comp (hU.isExtEquivForBelow_preimage y)
  rwa [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι] at h

/-- The corepresentable functor of `c` used to cover functors. -/
private abbrev coyo (c : C) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op c)

/-- Given the local-to-global statement below `n`, the sections of `N` at `d` whose annihilator is
dense below `n` form a subgroup. -/
private def denseBelowSubgroup (hL : LocalToGlobal.{t} F n)
    (N : C ⥤ AddCommGrpCat.{max u v w}) (d : C) : AddSubgroup (N.obj d) :=
  N.annihilatorSubgroup.{max u w} d (DenseBelow F n) (denseBelow_top _)
    (fun _ _ ha hb ↦ hL.denseBelow_inf ha hb) (fun _ _ hle hU ↦ hL.denseBelow_mono hU hle)

/-- If the annihilators of all sections of each `N j` are dense below `n`, the same holds for the
coproduct, given the local-to-global statement below `n`. -/
private lemma denseBelow_annihilatorSubfunctor_sigma (hL : LocalToGlobal.{t} F n)
    {J : Type (max u v w)} (N : J → C ⥤ AddCommGrpCat.{max u v w})
    (hN : ∀ j d (s : (N j).obj d), DenseBelow F n ((N j).annihilatorSubfunctor.{max u w} s)) (d : C)
    (s : (∐ N).obj d) : DenseBelow F n ((∐ N).annihilatorSubfunctor.{max u w} s) := by
  -- the sections with annihilator dense below `n` form a subgroup containing every summand
  let S := denseBelowSubgroup hL (∐ N) d
  have hcolim := isColimitOfPreserves ((evaluation C AddCommGrpCat.{max u v w}).obj d)
    (colimit.isColimit (Discrete.functor N))
  have h_mk : AddCommGrpCat.ofHom (QuotientAddGroup.mk' S) = 0 := by
    refine hcolim.hom_ext fun ⟨j⟩ ↦ ?_
    ext x
    simp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero,
      zero_apply, AddCommGrpCat.hom_ofHom, comp_zero]
    exact (QuotientAddGroup.eq_zero_iff _).2 <| (Functor.mem_annihilatorSubgroup_iff ..).2
      (hL.denseBelow_mono (hN j d x) ((Sigma.ι N j).annihilatorSubfunctor_le_app x))
  exact (Functor.mem_annihilatorSubgroup_iff ..).1 <|
    (QuotientAddGroup.eq_zero_iff s).1 (congrArg (fun g ↦ g.hom s) h_mk)

/-- If `U` is dense below `n`, the annihilator of every section of `ℤ[h_c] / ℤ[U]` is dense below
`n`, given the local-to-global statement below `n`. -/
private lemma denseBelow_annihilatorSubfunctor_cokernel (hL : LocalToGlobal.{t} F n)
    {c : C} {U : Subfunctor (coyo.{w} c)} (hU : DenseBelow F n U) (d : C)
    (s : (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).obj d) :
    DenseBelow F n (Functor.annihilatorSubfunctor.{max u w}
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) s) := by
  let Q := cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)
  let π : coyo.{w} c ⋙ AddCommGrpCat.free ⟶ Q := cokernel.π _
  let S := denseBelowSubgroup hL Q d
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (π.app d)).1 inferInstance s
  refine (Functor.mem_annihilatorSubgroup_iff ..).1 <|
    (AddSubgroup.closure_le (K := S)).2 ?_ (AddMonoidHom.mem_closure_range_freeMk _ z)
  rintro _ ⟨f, rfl⟩
  exact (Functor.mem_annihilatorSubgroup_iff ..).2 <|
    hL.denseBelow_mono (hU.preimage _) (U.preimage_le_annihilatorSubfunctor_cokernel f)

/-- **The covering step.** Assume the local-to-global statement below `n`, and that every functor
whose sections have annihilators dense below `n` has no cohomology below `n`. Let `N` be generated
by sections `s j ∈ N(c j)` killed by subfunctors `U j` that are dense below `n + 1`. Then
`Extᵏ(N, F)` vanishes for `k ≤ n`. -/
private lemma subsingleton_ext_of_cover (hL : LocalToGlobal.{t} F n)
    (hA : ∀ N : C ⥤ AddCommGrpCat.{max u v w},
      (∀ d (s : N.obj d), DenseBelow F n (N.annihilatorSubfunctor.{max u w} s)) →
      ∀ k < n, Subsingleton (Ext.{t} N F k))
    {N : C ⥤ AddCommGrpCat.{max u v w}} {J : Type (max u v w)} (c : J → C)
    (s : ∀ j, N.obj (c j)) (U : ∀ j, Subfunctor (coyo.{w} (c j)))
    (hU : ∀ j, DenseBelow F (n + 1) (U j))
    (hUs : ∀ j, U j ≤ N.annihilatorSubfunctor.{max u w} (s j))
    (hgen : ∀ d (x : N.obj d),
      x ∈ AddSubgroup.closure {y | ∃ j, ∃ f : c j ⟶ d, N.map f (s j) = y}) :
    ∀ k < n + 1, Subsingleton (Ext.{t} N F k) := by
  let Q (j : J) := cokernel (Functor.whiskerRight (U j).ι AddCommGrpCat.free)
  -- the map `ℤ[h_{c j}] / ℤ[U j] ⟶ N` sending the class of `𝟙` to `s j`
  let q (j : J) : Q j ⟶ N :=
    cokernel.desc _ (((Functor.CorepresentableBy.uliftCoyoneda.{max u w}
      (Opposite.op (c j))).freeHomAddEquiv N).symm (s j)) <| by
      refine AddCommGrpCat.free_natTrans_ext fun d f ↦ ?_
      rw [Subfunctor.whiskerRight_ι_free_comp_app_freeMk,
        uliftCoyoneda_freeHomAddEquiv_symm_app_freeMk, NatTrans.app_zero, AddCommGrpCat.zero_apply]
      exact (N.mem_annihilatorSubfunctor_iff _ _).1 (hUs j d f.prop)
  let p : (∐ Q) ⟶ N := Sigma.desc q
  have hιq (j : J) : Sigma.ι Q j ≫ p = q j := Sigma.ι_comp_desc q j
  have hπq (j : J) :
      cokernel.π _ ≫ q j = ((Functor.CorepresentableBy.uliftCoyoneda.{max u w}
        (Opposite.op (c j))).freeHomAddEquiv N).symm (s j) :=
    cokernel.π_desc _ _ _
  have hp_app (d : C) : Epi (p.app d) := by
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ ?_
    refine (AddSubgroup.closure_le (K := (p.app d).hom.range)).2 ?_ (hgen d x)
    rintro _ ⟨j, f, rfl⟩
    -- the class of `f` in the `j`-th summand maps to `N(f)(s j)`
    have h := uliftCoyoneda_freeHomAddEquiv_symm_app_freeMk.{max u w} N (s j) (d := d) ⟨f⟩
    rw [← hπq, ← hιq] at h
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact ⟨_, h⟩
  have hp : Epi p := NatTrans.epi_of_epi_app p
  have hQ (k : ℕ) (hk : k < n + 1) (j : J) : Subsingleton (Ext.{t} (Q j) F k) :=
    (subsingleton_ext_cokernel_congr (U j).preimage_id k).1 (hU j (𝟙 _) k hk)
  have hK : ∀ k < n, Subsingleton (Ext.{t} (kernel p) F k) := by
    refine hA _ fun d s ↦ ?_
    rw [← NatTrans.annihilatorSubfunctor_app_of_mono (kernel.ι p)]
    exact denseBelow_annihilatorSubfunctor_sigma hL Q
      (fun j ↦ denseBelow_annihilatorSubfunctor_cokernel hL ((hU j).of_le n.le_succ)) d _
  intro k hk
  have := hQ k hk
  have hP : Subsingleton (Ext.{t} (∐ Q) F k) :=
    (Ext.coproductAddEquiv (colimit.isColimit (Discrete.functor Q)) F k).injective.subsingleton
  have hinj := (TauCeti.kernelSequence_shortExact p).precomp_mk₀_g_injective F (n := k)
    fun m hm y ↦ ⟨0, @Subsingleton.elim _ (hK m (by lia)) _ _⟩
  -- the middle term of `ShortComplex.kernelSequence p` is `∐ Q` by definition
  have : Subsingleton (Ext.{t} (ShortComplex.kernelSequence p).X₂ F k) := hP
  exact hinj.subsingleton

/-- The local-to-global statement and the vanishing for functors with dense annihilators, proved
together by induction on the degree. -/
private lemma localToGlobal_and_subsingleton_ext (n : ℕ) :
    LocalToGlobal.{t} F n ∧ ∀ N : C ⥤ AddCommGrpCat.{max u v w},
      (∀ d (s : N.obj d), DenseBelow F n (N.annihilatorSubfunctor.{max u w} s)) →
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
        (fun y ↦ U.preimage (uliftCoyonedaEquiv.{max u w}.symm y.2)) (fun y ↦ hU.preimage _)
        (fun y ↦ U.preimage_le_annihilatorSubfunctor_cokernel y.2) fun d x ↦ ?_
      obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (π.app d)).1 inferInstance x
      refine AddSubgroup.closure_mono ?_ (AddMonoidHom.mem_closure_range_freeMk _ z)
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨d, y⟩, 𝟙 d, by simp⟩
    · -- cover `N` by the classes of all its sections
      exact subsingleton_ext_of_cover hL hA (J := Σ d, N.obj d) (fun s ↦ s.1) (fun s ↦ s.2)
        (fun s ↦ N.annihilatorSubfunctor.{max u w} s.2) (fun s ↦ hN _ _) (fun _ ↦ le_rfl)
        fun d x ↦ AddSubgroup.subset_closure ⟨⟨d, x⟩, 𝟙 d, by simp⟩

/-- **Local-to-global for density.** If the subfunctor `U` of `Y` is dense for `F`, then the
inclusion `ℤ[U] ⟶ ℤ[Y]` induces bijections `Extⁿ(ℤ[Y], F) ≃ Extⁿ(ℤ[U], F)` for all `n`. -/
theorem Subfunctor.IsDenseFor.isExtEquivFor {Y : C ⥤ Type (max u v w)} {U : Subfunctor Y}
    (h : U.IsDenseFor.{t} F) : IsExtEquivFor.{t} F (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  (isExtEquivFor_iff_of_shortExact U.shortExact_free).2 fun k ↦
    (localToGlobal_and_subsingleton_ext (k + 1)).1 U
      ((isDenseFor_iff_forall_denseBelow U).1 h _) k k.lt_succ_self

/-- If `ι : Y' ⟶ Y` is injective at every object and its range is dense for `F`, then
`ℤ[ι] : ℤ[Y'] ⟶ ℤ[Y]` induces bijections on `Ext(-, F)`. -/
theorem Subfunctor.IsDenseFor.isExtEquivFor_whiskerRight_of_range {Y' Y : C ⥤ Type (max u v w)}
    (ι : Y' ⟶ Y) (hι : ∀ A, Function.Injective (ι.app A))
    (h : (Subfunctor.range ι).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (Functor.whiskerRight ι AddCommGrpCat.free) := by
  have (A : C) : Mono (ι.app A) := (mono_iff_injective _).2 (hι A)
  have : Mono ι := NatTrans.mono_of_mono_app ι
  exact (isExtEquivFor_map_iff_of_range_eq
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free) ι rfl).2 h.isExtEquivFor

/-- If the annihilator of every section of `N` is dense for `F`, then `Extᵏ(N, F)` vanishes in
every degree `k`. -/
lemma subsingleton_ext_of_forall_isDenseFor_annihilatorSubfunctor
    {N : C ⥤ AddCommGrpCat.{max u v w}}
    (h : ∀ d (s : N.obj d), (N.annihilatorSubfunctor.{max u w} s).IsDenseFor.{t} F) (k : ℕ) :
    Subsingleton (Ext.{t} N F k) :=
  (localToGlobal_and_subsingleton_ext (k + 1)).2 N
    (fun d s ↦ (isDenseFor_iff_forall_denseBelow _).1 (h d s) _) k k.lt_succ_self

/-- If every section of the kernel and of the cokernel of `α : M ⟶ N` is locally zero for `F`,
that is, its annihilator is dense for `F`, then `α` is an equivalence for `F`. -/
theorem isExtEquivFor_of_isDenseFor_annihilatorSubfunctor {M N : C ⥤ AddCommGrpCat.{max u v w}}
    (α : M ⟶ N) (hker : ∀ d (s : (kernel α).obj d),
      ((kernel α).annihilatorSubfunctor.{max u w} s).IsDenseFor.{t} F)
    (hcoker : ∀ d (s : (cokernel α).obj d),
      ((cokernel α).annihilatorSubfunctor.{max u w} s).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F α :=
  isExtEquivFor_of_subsingleton_ext_kernel_cokernel α
    (subsingleton_ext_of_forall_isDenseFor_annihilatorSubfunctor hker)
    (subsingleton_ext_of_forall_isDenseFor_annihilatorSubfunctor hcoker)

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
  (isExtEquivFor_map_iff_of_range_eq ((Functor.whiskeringRight C _ _).obj AddCommGrpCat.free) _
    (range_homOfLe hAB)).2 h.isExtEquivFor

/-- If `V` is dense in `Y` and the preimage of `U` in `V` is dense in `V`, then `U` is dense in
`Y`. -/
lemma IsDenseFor.trans {U V : Subfunctor Y} (h : V.IsDenseFor.{t} F)
    (k : (U.preimage V.ι).IsDenseFor.{t} F) : U.IsDenseFor.{t} F := by
  refine (isDenseFor_iff_forall_isExtEquivFor U).2 fun R _ y ↦ ?_
  -- compare `y⁻¹ U` and `y⁻¹ V` through `y⁻¹ U ⊓ y⁻¹ V`
  have h_right : (U.preimage y ⊓ V.preimage y).preimage (V.preimage y).ι =
      (U.preimage V.ι).preimage (V.fromPreimage y) := by
    rw [inf_comm, preimage_ι_inf, ← preimage_comp, ← fromPreimage_ι, preimage_comp]
  -- `y⁻¹ U ⊓ y⁻¹ V ⟶ y⁻¹ V ⟶ R` is an equivalence
  have h_dense_right := k.preimage (V.fromPreimage y)
  rw [← h_right] at h_dense_right
  have h_inf := (IsDenseFor.isExtEquivFor_homOfLe inf_le_right h_dense_right).comp
    ((isDenseFor_iff_forall_isExtEquivFor V).1 h y)
  rw [← Functor.whiskerRight_comp, homOfLe_ι] at h_inf
  -- and so is `y⁻¹ U ⊓ y⁻¹ V ⟶ y⁻¹ U`, hence `y⁻¹ U ⟶ R` is one
  have h_dense := h.preimage ((U.preimage y).ι ≫ y)
  rw [preimage_comp, ← preimage_ι_inf] at h_dense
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

section AnnihilatorSubgroup

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]

/-- The sections of `N(c)` that are locally zero for `F`: those whose annihilator is dense for
`F`. -/
def Functor.denseAnnihilatorSubgroup (N F : C ⥤ AddCommGrpCat.{max u v w}) (c : C) :
    AddSubgroup (N.obj c) :=
  N.annihilatorSubgroup.{max u w} c (fun U ↦ U.IsDenseFor.{t} F) (Subfunctor.isDenseFor_top _)
    (fun _ _ ha hb ↦ ha.inf hb) (fun _ _ hle h ↦ h.mono hle)

variable {F : C ⥤ AddCommGrpCat.{max u v w}}

/-- Membership in `N.denseAnnihilatorSubgroup F c`. -/
@[simp]
theorem Functor.mem_denseAnnihilatorSubgroup_iff {N : C ⥤ AddCommGrpCat.{max u v w}} {c : C}
    (s : N.obj c) :
    s ∈ N.denseAnnihilatorSubgroup.{t} F c ↔
      (N.annihilatorSubfunctor.{max u w} s).IsDenseFor.{t} F :=
  Functor.mem_annihilatorSubgroup_iff ..

/-- If `S ⊆ W` is dense for `F` and the section `s : N(c)` vanishes after every `g : c ⟶ d` that
moves a point `x : W(c)` into `S`, then `s` is locally zero for `F`. -/
theorem Functor.mem_denseAnnihilatorSubgroup_of_isDenseFor {W : C ⥤ Type (max u v w)}
    {N : C ⥤ AddCommGrpCat.{max u v w}} {S : Subfunctor W} (hS : S.IsDenseFor.{t} F) {c : C}
    (x : W.obj c) (s : N.obj c)
    (hzero : ∀ (d : C) (g : c ⟶ d), W.map g x ∈ S.obj d → N.map g s = 0) :
    s ∈ N.denseAnnihilatorSubgroup.{t} F c :=
  (Functor.mem_denseAnnihilatorSubgroup_iff s).2 <|
    hS.of_preimage_le (uliftCoyonedaEquiv.{max u w}.symm x) fun d g hg ↦ by
      rw [Subfunctor.preimage_obj, Set.mem_preimage, uliftCoyonedaEquiv_symm_apply_app] at hg
      simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk] at hg
      exact (N.mem_annihilatorSubfunctor_iff s _).2 (hzero d g.down hg)

end AnnihilatorSubgroup

end CategoryTheory
