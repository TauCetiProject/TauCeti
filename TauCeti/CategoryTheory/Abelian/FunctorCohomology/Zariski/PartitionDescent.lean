/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.CoeffSupport
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
public import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.RingTheory.Idempotents.Comparable
import TauCeti.RingTheory.Idempotents.Product

/-!
# Partitions give Zariski descent

Let `ι : C ⥤ CommRingCat` attach a commutative ring to each object of `C`, and let
`F : C ⥤ AddCommGrpCat` be a coefficient functor with partitions (`CategoryTheory.HasPartitions`):
objects can be cut along the idempotents of their rings, and `F` turns such cuts into products.
For a functor `R` corepresented by `A` (via `h : R.CorepresentableBy A`) and `a : ι A`, the
points of `R` whose map out of `A` kills `a` form a subfunctor `h.killingPoints ι a`
(`CategoryTheory.Functor.CorepresentableBy.killingPoints`).

* `CategoryTheory.HasPartitions.isDenseFor_killingPoints_sup`: for an idempotent `e` of `ι A`, the
  points whose map out of `A` kills `e` or kills `1 - e` form a subfunctor of `R` dense for `F`.
  Over the universal point, the two halves are corepresented by the two factors of `ι A`, so
  Mayer–Vietoris identifies the cohomology of their union with `F(A)` in degree `0`, and with `0`
  above.
* `CategoryTheory.HasPartitions.hasZariskiDescent`: let `η : ι ⟶ κ` be injective at each object,
  and suppose that any `a, b` in `κ A` have an idempotent `e` of `ι A` with `a ∣ η e * b` and
  `b ∣ (1 - η e) * a`. Then `F` has Zariski descent for `κ`: the elements `a` of `κ A` for which
  the points killing `a`, together with a Zariski-locally everything subfunctor `V`, form a dense
  subfunctor make up an ideal, and the partitions show that no maximal ideal contains it.

## References

* [ShortProof]: `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6`, file `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.elemKillingMaps`, `New.Variety.preimage_pointMap_elemKillingMaps_sup`,
  `New.Variety.bijective_map_prod_map_of_idempotent`,
  `New.Variety.exists_dvd_idempotent_of_notMem`,
  `New.Variety.HasPartitions.isCohomDense_partition`,
  `New.Variety.HasPartitions.hasZariskiDescent`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations,
  with an arbitrary corepresentation in place of the functor of maps out of `A`.
-/

public section

open CategoryTheory Limits Abelian

universe t t' w w' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}}

open Functor.CorepresentableBy

section Partition

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {R : C ⥤ Type w} {A : C}

omit [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})] in
/-- Let `R` be corepresented by `A`, and let `π : A ⟶ B` and `ρ : A ⟶ E` corepresent the points
killing `a` and the points killing `b`. If `x ↦ (F(π) x, F(ρ) x)` is bijective, then
`ℤ[points killing a] ⊞ ℤ[points killing b] ⟶ ℤ[R]` is an equivalence for `F`: both sides are
projective, and in degree `0` the map is `x ↦ (F(π) x, F(ρ) x)`. -/
private lemma isExtEquivFor_biprod_desc_killingPoints (h : R.CorepresentableBy A)
    {a b : ι.obj A} {B E : C} {π : A ⟶ B} {ρ : A ⟶ E} (hπ : ι.map π a = 0)
    (hπu : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f)
    (hρ : ι.map ρ b = 0)
    (hρu : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f b = 0 → ∃! g : E ⟶ B', ρ ≫ g = f)
    (hbij : Function.Bijective fun x : F.obj A ↦ (F.map π x, F.map ρ x)) :
    IsExtEquivFor.{t} F
      (biprod.desc (Functor.whiskerRight (h.killingPoints ι a).ι AddCommGrpCat.free)
        (Functor.whiskerRight (h.killingPoints ι b).ι AddCommGrpCat.free)) := by
  set U := h.killingPoints ι a
  set V := h.killingPoints ι b
  let eU : U.toFunctor.CorepresentableBy B := h.killingPointsCorepresentableBy ι hπ hπu
  let eV : V.toFunctor.CorepresentableBy E := h.killingPointsCorepresentableBy ι hρ hρu
  have := h.isCorepresentable
  have := eU.isCorepresentable
  have := eV.isCorepresentable
  let α := biprod.desc (Functor.whiskerRight U.ι AddCommGrpCat.free)
    (Functor.whiskerRight V.ι AddCommGrpCat.free)
  rw [isExtEquivFor_iff]
  intro n
  cases n with
  | succ n =>
    have := Ext.subsingleton_of_projective.{t} (R ⋙ AddCommGrpCat.free) F n
    have := Ext.subsingleton_of_projective.{t}
      ((U.toFunctor ⋙ AddCommGrpCat.free) ⊞ (V.toFunctor ⋙ AddCommGrpCat.free)) F n
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | zero =>
    have key : Ext.mk₀.{t} ∘ (fun g : R ⋙ AddCommGrpCat.free ⟶ F ↦ α ≫ g) =
        (Ext.mk₀ α).precomp F (zero_add 0) ∘ Ext.mk₀ := funext fun g ↦ by
      simp [Ext.precomp, Ext.bilinearComp_apply_apply]
    rw [← (Ext.mk₀_bijective.{t} (R ⋙ AddCommGrpCat.free) F).of_comp_iff _, ← key]
    refine (Ext.mk₀_bijective.{t} _ F).comp ?_
    -- maps out of a biproduct are pairs of maps, and maps out of `ℤ[U]`, `ℤ[V]`, `ℤ[R]` are
    -- elements of `F(B)`, `F(E)`, `F(A)`
    let P (k : (U.toFunctor ⋙ AddCommGrpCat.free) ⊞ (V.toFunctor ⋙ AddCommGrpCat.free) ⟶ F) :=
      (biprod.inl ≫ k, biprod.inr ≫ k)
    have hP : Function.Bijective P :=
      ⟨fun k₁ k₂ hk ↦ biprod.hom_ext' _ _ (congrArg (·.1) hk) (congrArg (·.2) hk),
        fun ⟨k₁, k₂⟩ ↦ ⟨biprod.desc k₁ k₂, by simp [P]⟩⟩
    rw [← hP.of_comp_iff']
    let Q := Prod.map (eU.freeHomAddEquiv F) (eV.freeHomAddEquiv F)
    have hQ : Function.Bijective Q :=
      (eU.freeHomAddEquiv F).bijective.prodMap (eV.freeHomAddEquiv F).bijective
    rw [← hQ.of_comp_iff', ← (h.freeHomAddEquiv F).symm.bijective.of_comp_iff]
    have hfun : (Q ∘ P ∘ fun g ↦ α ≫ g) ∘ (h.freeHomAddEquiv F).symm =
        fun x ↦ (F.map π x, F.map ρ x) := by
      funext x
      have hU := h.freeHomAddEquiv_whiskerRight_comp eU U.ι F ((h.freeHomAddEquiv F).symm x)
      have hV := h.freeHomAddEquiv_whiskerRight_comp eV V.ι F ((h.freeHomAddEquiv F).symm x)
      -- the inclusions take the universal points of `U` and `V` to the points `π` and `ρ` of `R`
      have hvU : U.ι.app B (eU.homEquiv (𝟙 B)) = h.homEquiv (π ≫ 𝟙 B) :=
        h.killingPointsCorepresentableBy_homEquiv_val ι hπ hπu (𝟙 B)
      have hvV : V.ι.app E (eV.homEquiv (𝟙 E)) = h.homEquiv (ρ ≫ 𝟙 E) :=
        h.killingPointsCorepresentableBy_homEquiv_val ι hρ hρu (𝟙 E)
      rw [AddEquiv.apply_symm_apply, hvU, Equiv.symm_apply_apply, Category.comp_id] at hU
      rw [AddEquiv.apply_symm_apply, hvV, Equiv.symm_apply_apply, Category.comp_id] at hV
      exact Prod.ext (by simpa [P, Q, α, eU] using hU) (by simpa [P, Q, α, eV] using hV)
    rwa [hfun]

/-- Let `F` have partitions for `ι`, and let `R` be corepresented by `A`. For an idempotent `e` of
`ι A`, the inclusion into `R` of the points killing `e` or killing `1 - e` is an equivalence
for `F`. -/
theorem HasPartitions.isExtEquivFor_killingPoints_sup (hF : HasPartitions ι F)
    (h : R.CorepresentableBy A) {e : ι.obj A} (he : IsIdempotentElem e) :
    IsExtEquivFor.{t} F
      (Functor.whiskerRight (h.killingPoints ι e ⊔ h.killingPoints ι (1 - e)).ι
        AddCommGrpCat.free) := by
  by_cases h1 : e = 1
  · have htop : h.killingPoints ι e ⊔ h.killingPoints ι (1 - e) = ⊤ := by
      rw [h1, sub_self, h.killingPoints_zero, sup_top_eq]
    rw [htop]
    exact isExtEquivFor_of_isIso _
  by_cases h0 : e = 0
  · have htop : h.killingPoints ι e ⊔ h.killingPoints ι (1 - e) = ⊤ := by
      rw [h0, h.killingPoints_zero, top_sup_eq]
    rw [htop]
    exact isExtEquivFor_of_isIso _
  -- The two halves are corepresented by the cuts `π` (killing `e`) and `ρ` (killing `1 - e`).
  obtain ⟨B, π, hπ, hπs, hπk, hπu⟩ := hF.exists_quotient he h1
  obtain ⟨E, ρ, hρ, hρs, hρk, hρu⟩ :=
    hF.exists_quotient he.one_sub fun h' ↦ h0 (by simpa using h')
  set U := h.killingPoints ι e
  set V := h.killingPoints ι (1 - e)
  -- Mayer–Vietoris: the intersection kills `1`, so its rings and its cohomology vanish.
  have hg : IsExtEquivFor.{t} F (U.mayerVietorisShortComplex V).g := by
    refine isExtEquivFor_g_of_shortExact (U.shortExact_mayerVietorisShortComplex V) fun n ↦
      hF.subsingleton_ext_free_of_subsingleton_ring (U ⊓ V).toFunctor (fun D r ↦ ?_) n
    obtain ⟨hrU, hrV⟩ := r.property
    rw [mem_killingPoints_iff] at hrU hrV
    rw [map_sub, map_one, hrU, sub_zero] at hrV
    exact subsingleton_of_zero_eq_one hrV.symm
  have hcomp : (U.mayerVietorisShortComplex V).g ≫
      Functor.whiskerRight (U ⊔ V).ι AddCommGrpCat.free =
      biprod.desc (Functor.whiskerRight U.ι AddCommGrpCat.free)
        (Functor.whiskerRight V.ι AddCommGrpCat.free) := by
    apply biprod.hom_ext' <;>
      simp [Subfunctor.mayerVietorisShortComplex, ← Functor.whiskerRight_comp]
  refine (hg.comp_iff_right _).1 ?_
  rw [hcomp]
  -- The sum of the two halves is `ℤ[R]` for `F`, since `ι A ≃ ι B × ι E`.
  exact isExtEquivFor_biprod_desc_killingPoints h hπ hπu hρ hρu
    (hF.bijective_prod π ρ (he.bijective_prod_of_ker_le (ι.map π).hom (ι.map ρ).hom
      hπ hρ hπs hρs hπk hρk))

/-- Let `F` have partitions for `ι`, and let `R` be corepresented by `A`. For an idempotent `e` of
`ι A`, the points of `R` whose map out of `A` kills `e` or kills `1 - e` form a subfunctor dense
for `F`. -/
theorem HasPartitions.isDenseFor_killingPoints_sup (hF : HasPartitions ι F)
    (h : R.CorepresentableBy A) {e : ι.obj A} (he : IsIdempotentElem e) :
    (h.killingPoints ι e ⊔ h.killingPoints ι (1 - e)).IsDenseFor.{t} F := by
  refine (Subfunctor.isDenseFor_iff_forall_isExtEquivFor _).2 fun R' _ y ↦ ?_
  rw [Subfunctor.preimage_sup, h.preimage_killingPoints ι R'.corepresentableBy,
    h.preimage_killingPoints ι R'.corepresentableBy, map_sub, map_one]
  exact hF.isExtEquivFor_killingPoints_sup R'.corepresentableBy (he.map _)

end Partition

section Descent

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [∀ X : C ⥤ Type (max u v w), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {κ : C ⥤ CommRingCat.{w'}}

/-- Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be such that any `a, b` in `κ A` have an
idempotent `e` of `ι A` with `a ∣ η e * b` and `b ∣ (1 - η e) * a`. If `R` is corepresented by `A`
and `V ⊆ R` is Zariski-locally everything for `κ`, then the points killing `1` in `κ`, together
with `V`, form a dense subfunctor. -/
theorem HasPartitions.isDenseFor_killingPoints_one_sup (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hcomp : ∀ (A : C) (a b : κ.obj A), ∃ e : ι.obj A,
      IsIdempotentElem e ∧ a ∣ η.app A e * b ∧ b ∣ (1 - η.app A e) * a)
    {R : C ⥤ Type (max u v w)} {A : C} (h : R.CorepresentableBy A) {V : Subfunctor R}
    (hV : V.IsZariskiLocallyTop κ) : (h.killingPoints κ 1 ⊔ V).IsDenseFor.{t} F := by
  -- The `a` for which the points killing `a`, together with `V`, are dense form an ideal.
  let I : Ideal (κ.obj A) :=
    { carrier := {a | (h.killingPoints κ a ⊔ V).IsDenseFor.{t} F}
      add_mem' := fun {a b} ha hb ↦ (Subfunctor.IsDenseFor.inf ha hb).mono fun B r ⟨hra, hrb⟩ ↦ by
        rcases hra with hra | hra
        · rcases hrb with hrb | hrb
          · exact Or.inl (h.killingPoints_inf_le_add κ a b B ⟨hra, hrb⟩)
          · exact Or.inr hrb
        · exact Or.inr hra
      zero_mem' := by
        -- membership in the carrier, by definition
        change (h.killingPoints κ 0 ⊔ V).IsDenseFor.{t} F
        rw [h.killingPoints_zero, top_sup_eq]
        exact Subfunctor.isDenseFor_top R
      smul_mem' := fun c a ha ↦
        Subfunctor.IsDenseFor.mono ha (sup_le_sup_right (h.killingPoints_le_mul κ c a) V) }
  -- membership in `I`, by definition of `I`
  have mem_I {a : κ.obj A} : a ∈ I ↔ (h.killingPoints κ a ⊔ V).IsDenseFor.{t} F := Iff.rfl
  -- No maximal ideal `m` contains `I`: take `g ∉ m` whose inversion puts the universal point in
  -- `V`, and an idempotent `e` with `η e ∉ m` divisible by `g`; then `η e ∈ I`.
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨g, hg, hgV⟩ := (Subfunctor.isZariskiLocallyTop_iff _ _).1 hV A (h.homEquiv (𝟙 A)) m hm
    obtain ⟨e, he_m, he, hge⟩ :=
      TauCeti.exists_dvd_map_idempotent_of_notMem (η.app A).hom (hcomp A) hm hg
    refine he_m (hIm (mem_I.2 ?_))
    refine (hF.isDenseFor_killingPoints_sup h he).mono fun B r hr ↦ ?_
    rcases hr with hr | hr
    · refine Or.inl ?_
      rw [mem_killingPoints_iff] at hr ⊢
      rw [← NatTrans.naturality_apply, hr, map_zero]
    · refine Or.inr ?_
      rw [mem_killingPoints_iff, map_sub, map_one, sub_eq_zero] at hr
      have hunit : IsUnit (κ.map (h.homEquiv.symm r) g) := by
        refine isUnit_of_dvd_one ?_
        rw [← map_one (η.app B).hom, hr, NatTrans.naturality_apply]
        exact map_dvd (κ.map (h.homEquiv.symm r)).hom hge
      have hrV := hgV B (h.homEquiv.symm r) hunit
      rwa [← h.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at hrV
  exact mem_I.1 (hI ▸ Submodule.mem_top)

/-- Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be injective at each object. For `R`
corepresented by `A` and any `V ⊆ R`, the subfunctor `V` is dense in the union of `V` with the
points killing `1` in `κ`: over a point of the union in `V` there is nothing to show, and over a
point killing `1` all rings vanish. -/
theorem HasPartitions.isDenseFor_preimage_killingPoints_one_sup (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hη : ∀ A : C, Function.Injective (η.app A)) {R : C ⥤ Type (max u v w)} {A : C}
    (h : R.CorepresentableBy A) (V : Subfunctor R) :
    (V.preimage (h.killingPoints κ 1 ⊔ V).ι).IsDenseFor.{t} F := by
  rw [Subfunctor.isDenseFor_iff_forall_isExtEquivFor]
  intro R' _ y'
  let h' := R'.corepresentableBy
  have hr' {D : C} (r' : R'.obj D) :
      r' = R'.map (h'.homEquiv.symm r') (h'.homEquiv (𝟙 _)) := by
    rw [← h'.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rcases (y'.app _ (h'.homEquiv (𝟙 _))).property with hp | hp
  · -- The universal point kills `1`: every ring under it is zero.
    have hz (D : C) (r' : R'.obj D) : Subsingleton (ι.obj D) := by
      have hk : (y'.app D r').val ∈ (h.killingPoints κ 1).obj D := by
        rw [hr' r', NatTrans.naturality_apply]
        exact (h.killingPoints κ 1).map _ hp
      rw [mem_killingPoints_iff, map_one] at hk
      refine subsingleton_of_zero_eq_one (hη D ?_)
      rw [map_zero, map_one, hk]
    exact isExtEquivFor_of_subsingleton _
      (hF.subsingleton_ext_free_of_subsingleton_ring R' hz)
      (hF.subsingleton_ext_free_of_subsingleton_ring _ fun D r ↦ hz D r.val)
  · -- The universal point lies in `V`: so does every point.
    have htop : (V.preimage (h.killingPoints κ 1 ⊔ V).ι).preimage y' = ⊤ := by
      refine eq_top_iff.2 fun D r' _ ↦ ?_
      simp only [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.ι_app, TypeCat.hom_ofHom]
      rw [hr' r', NatTrans.naturality_apply]
      exact V.map _ hp
    rw [htop]
    exact isExtEquivFor_of_isIso _

/-- Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be injective at each object, such that
any `a, b` in `κ A` have an idempotent `e` of `ι A` with `a ∣ η e * b` and `b ∣ (1 - η e) * a`.
Then every Zariski-locally everything subfunctor (for `κ`) of a corepresentable functor is dense
for `F`. -/
theorem HasPartitions.isDenseFor_of_isZariskiLocallyTop (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hη : ∀ A : C, Function.Injective (η.app A))
    (hcomp : ∀ (A : C) (a b : κ.obj A), ∃ e : ι.obj A,
      IsIdempotentElem e ∧ a ∣ η.app A e * b ∧ b ∣ (1 - η.app A e) * a)
    {R : C ⥤ Type (max u v w)} {A : C} (h : R.CorepresentableBy A) {V : Subfunctor R}
    (hV : V.IsZariskiLocallyTop κ) : V.IsDenseFor.{t} F :=
  (hF.isDenseFor_killingPoints_one_sup η hcomp h hV).trans
    (hF.isDenseFor_preimage_killingPoints_one_sup η hη h V)

/-- **Zariski descent from partitions.** Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be
injective at each object, such that any `a, b` in `κ A` have an idempotent `e` of `ι A` with
`a ∣ η e * b` and `b ∣ (1 - η e) * a`. Then `F` has Zariski descent for `κ`. -/
theorem HasPartitions.hasZariskiDescent (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hη : ∀ A : C, Function.Injective (η.app A))
    (hcomp : ∀ (A : C) (a b : κ.obj A), ∃ e : ι.obj A,
      IsIdempotentElem e ∧ a ∣ η.app A e * b ∧ b ∣ (1 - η.app A e) * a) :
    HasZariskiDescent.{t} κ F := by
  refine (hasZariskiDescent_iff κ F).2 fun Y U hU ↦ ?_
  refine (Subfunctor.isDenseFor_iff_forall_isExtEquivFor _).2 fun R _ y ↦ ?_
  exact (hF.isDenseFor_of_isZariskiLocallyTop η hη hcomp R.corepresentableBy
    (hU.preimage y)).isExtEquivFor

end Descent

end CategoryTheory
