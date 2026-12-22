/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.CoeffSupport
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
import Mathlib.Tactic.LinearCombination

/-!
# Partitions give Zariski descent

Let `ι : C ⥤ CommRingCat` attach a commutative ring to each object of `C`, and let
`F : C ⥤ AddCommGrpCat` be a coefficient functor with partitions (`CategoryTheory.HasPartitions`):
objects can be cut along the idempotents of their rings, and `F` turns such cuts into products.
For a functor `R` corepresented by `A` (via `h : R.CorepresentableBy A`) and `a : ι A`, the
points of `R` whose map out of `A` kills `a` form a subfunctor `h.killing ι a`.

* `CategoryTheory.HasPartitions.isDenseFor_killing_sup`: for an idempotent `e` of `ι A`, the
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

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})

namespace Functor.CorepresentableBy

variable {R : C ⥤ Type w} {A : C} (h : R.CorepresentableBy A)

/-- For `R` corepresented by `A` and `a : ι A`, the subfunctor of `R` of the points whose map
`A ⟶ B` sends `a` to `0`. -/
def killing (a : ι.obj A) : Subfunctor R where
  obj B := {r | ι.map (h.homEquiv.symm r) a = 0}
  map {B B'} g r hr := by
    change ι.map (h.homEquiv.symm (R.map g r)) a = 0
    rw [← h.homEquiv_symm_comp, Functor.map_comp, CommRingCat.comp_apply, hr, _root_.map_zero]

variable {ι h}

/-- A point lies in `h.killing ι a` exactly when its map out of `A` kills `a`. -/
@[simp]
lemma mem_killing_iff (a : ι.obj A) {B : C} (r : R.obj B) :
    r ∈ (h.killing ι a).obj B ↔ ι.map (h.homEquiv.symm r) a = 0 :=
  Iff.rfl

variable (ι h)

/-- Every point kills `0`. -/
@[simp]
lemma killing_zero : h.killing ι 0 = ⊤ := by
  ext B r
  simp

/-- The points killing `a` and `b` kill `a + b`. -/
lemma killing_inf_le_add (a b : ι.obj A) :
    h.killing ι a ⊓ h.killing ι b ≤ h.killing ι (a + b) := fun B r ⟨ha, hb⟩ ↦ by
  rw [mem_killing_iff] at ha hb ⊢
  rw [_root_.map_add, ha, hb, add_zero]

/-- The points killing `a` kill every multiple of `a`. -/
lemma killing_le_mul (c a : ι.obj A) : h.killing ι a ≤ h.killing ι (c * a) := fun B r ha ↦ by
  rw [mem_killing_iff] at ha ⊢
  rw [_root_.map_mul, ha, mul_zero]

/-- The preimage of `h.killing ι a` under `y : R' ⟶ R` consists of the points killing the image
of `a` under the map `k : A ⟶ A'` classifying the image of the universal point of `R'`. -/
lemma preimage_killing {R' : C ⥤ Type w} {A' : C} (h' : R'.CorepresentableBy A') (y : R' ⟶ R)
    (a : ι.obj A) :
    (h.killing ι a).preimage y =
      h'.killing ι (ι.map (h.homEquiv.symm (y.app A' (h'.homEquiv (𝟙 A')))) a) := by
  ext B r
  have hk : h.homEquiv.symm (y.app B r) =
      h.homEquiv.symm (y.app A' (h'.homEquiv (𝟙 A'))) ≫ h'.homEquiv.symm r := by
    rw [h.homEquiv_symm_comp, ← NatTrans.naturality_apply, ← h'.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_killing_iff]
  rw [hk, Functor.map_comp, CommRingCat.comp_apply]

/-- A map `π : A ⟶ B` killing `a`, through which every map killing `a` factors uniquely,
corepresents the subfunctor of points killing `a`. -/
@[expose] noncomputable def killingCorepresentableBy {a : ι.obj A} {B : C} {π : A ⟶ B}
    (hπ : ι.map π a = 0)
    (huniv : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f) :
    (h.killing ι a).toFunctor.CorepresentableBy B where
  homEquiv {D} := Equiv.ofBijective
    (fun g ↦ ⟨h.homEquiv (π ≫ g), by
      rw [mem_killing_iff, Equiv.symm_apply_apply, Functor.map_comp, CommRingCat.comp_apply, hπ,
        _root_.map_zero]⟩)
    ⟨fun g₁ g₂ hg ↦ by
      have h₁₂ : π ≫ g₁ = π ≫ g₂ := h.homEquiv.injective (congrArg Subtype.val hg)
      have h₀ : ι.map (π ≫ g₁) a = 0 := by
        rw [Functor.map_comp, CommRingCat.comp_apply, hπ, _root_.map_zero]
      exact (huniv _ h₀).unique rfl h₁₂.symm,
    fun r ↦ by
      obtain ⟨g, hg, -⟩ := huniv _ r.property
      exact ⟨g, Subtype.ext (by simp [hg])⟩⟩
  homEquiv_comp {D D'} g f := Subtype.ext (by
    change h.homEquiv (π ≫ f ≫ g) = R.map g (h.homEquiv (π ≫ f))
    rw [← Category.assoc, h.homEquiv_comp])

/-- The point of `h.killing ι a` corresponding to `g : B ⟶ D` is the point of `R` classified by
`π ≫ g`. -/
lemma killingCorepresentableBy_homEquiv_val {a : ι.obj A} {B : C} {π : A ⟶ B}
    (hπ : ι.map π a = 0)
    (huniv : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f) {D : C}
    (g : B ⟶ D) :
    ((h.killingCorepresentableBy ι hπ huniv).homEquiv g).val = h.homEquiv (π ≫ g) :=
  rfl

/-- Under the additive Yoneda bijections, restricting `ℤ[R] ⟶ F` to the points killing `a` is
`F(π) : F(A) → F(B)`, for `π : A ⟶ B` corepresenting them. -/
lemma freeHomAddEquiv_killingCorepresentableBy_whiskerRight_comp {a : ι.obj A} {B : C}
    {π : A ⟶ B} (hπ : ι.map π a = 0)
    (huniv : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f)
    (F : C ⥤ AddCommGrpCat.{w}) (x : F.obj A) :
    (h.killingCorepresentableBy ι hπ huniv).freeHomAddEquiv F
      (Functor.whiskerRight (h.killing ι a).ι AddCommGrpCat.free ≫
        (h.freeHomAddEquiv F).symm x) = F.map π x := by
  rw [freeHomAddEquiv_apply, NatTrans.comp_app, Functor.whiskerRight_app]
  change ((h.freeHomAddEquiv F).symm x).app B
    (AddCommGrpCat.free.map ((h.killing ι a).ι.app B) (FreeAddCommGroup.of
      ((h.killingCorepresentableBy ι hπ huniv).homEquiv (𝟙 B)))) = F.map π x
  rw [← AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.free_map_apply, AddCommGrpCat.freeMk_eq_of,
    freeHomAddEquiv_symm_apply_app_of]
  change F.map (h.homEquiv.symm (h.homEquiv (π ≫ 𝟙 B))) x = F.map π x
  rw [Equiv.symm_apply_apply, Category.comp_id]

end Functor.CorepresentableBy

open Functor.CorepresentableBy

namespace Subfunctor

variable {ι} {Y R : C ⥤ Type w}

/-- The preimage of a Zariski-locally everything subfunctor is Zariski-locally everything. -/
lemma IsZariskiLocallyTop.preimage {U : Subfunctor Y} (hU : U.IsZariskiLocallyTop ι)
    (y : R ⟶ Y) : (U.preimage y).IsZariskiLocallyTop ι := by
  refine (isZariskiLocallyTop_iff _ _).2 fun A r m hm ↦ ?_
  obtain ⟨a, ha, hU⟩ := (isZariskiLocallyTop_iff _ _).1 hU A (y.app A r) m hm
  refine ⟨a, ha, fun B f hf ↦ ?_⟩
  change y.app B (R.map f r) ∈ U.obj B
  rw [NatTrans.naturality_apply]
  exact hU B f hf

end Subfunctor

/-- Two ring maps `p`, `q` out of `S`, onto, with `p e = 0`, `q (1 - e) = 0` and kernels inside
`(e)` and `(1 - e)` for an idempotent `e`, identify `S` with the product of their targets. -/
private lemma bijective_prod_of_isIdempotentElem {S S₁ S₂ : Type*} [CommRing S] [CommRing S₁]
    [CommRing S₂] (p : S →+* S₁) (q : S →+* S₂) {e : S} (he : IsIdempotentElem e) (hp : p e = 0)
    (hq : q (1 - e) = 0) (hps : Function.Surjective p) (hqs : Function.Surjective q)
    (hpk : RingHom.ker p ≤ Ideal.span {e}) (hqk : RingHom.ker q ≤ Ideal.span {1 - e}) :
    Function.Bijective fun x ↦ (p x, q x) := by
  have hq1 : q e = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at hq
    exact hq.symm
  refine ⟨fun x x' hxx ↦ ?_, fun ⟨y₁, y₂⟩ ↦ ?_⟩
  · have h₁ : x - x' ∈ RingHom.ker p := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg (·.1) hxx
    have h₂ : x - x' ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg (·.2) hxx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hpk h₁)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hqk h₂)
    -- `x - x' = e * (x - x') + (1 - e) * (x - x')`, and `e * (1 - e) = 0`
    linear_combination (-(a + b)) * he.eq - e * hb - (1 - e) * ha
  · obtain ⟨x, rfl⟩ := hps y₁
    obtain ⟨y, rfl⟩ := hqs y₂
    refine ⟨x + e * (y - x), ?_⟩
    simp [hp, hq1]

/-- If any `a, b` in `T` have an idempotent `e` of `S` with `a ∣ f e * b` and
`b ∣ (1 - f e) * a`, then every `g` outside a maximal ideal `m` of `T` divides some `f e ∉ m`
with `e` idempotent. -/
private lemma exists_dvd_map_idempotent_of_notMem {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hcomp : ∀ a b : T, ∃ e : S, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a)
    {m : Ideal T} (hm : m.IsMaximal) {g : T} (hg : g ∉ m) :
    ∃ e : S, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by
  obtain ⟨r, a, ha, hra⟩ := hm.exists_inv hg
  obtain ⟨e, he, hge, hae⟩ := hcomp g a
  refine ⟨e, fun hem ↦ ?_, he, ?_⟩
  · have h1e : 1 - f e ∈ m := (hm.isPrime.mem_or_mem (m.mem_of_dvd hae ha)).resolve_right hg
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem hem h1e))
  · have heq : f e = g * (r * f e) + f e * a := by linear_combination (-(f e)) * hra
    rw [heq]
    exact dvd_add (dvd_mul_right g _) hge

variable {ι}

/-- A morphism between objects whose `Ext` groups into `F` all vanish is an equivalence for `F`. -/
private lemma isExtEquivFor_of_subsingleton {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜]
    {F X X' : 𝒜} (α : X' ⟶ X) (hX : ∀ n, Subsingleton (Ext.{t} X F n))
    (hX' : ∀ n, Subsingleton (Ext.{t} X' F n)) : IsExtEquivFor.{t} F α :=
  (isExtEquivFor_iff α).2 fun n ↦ ⟨fun _ _ _ ↦ (hX n).elim _ _, fun _ ↦ ⟨0, (hX' n).elim _ _⟩⟩

section Partition

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {R : C ⥤ Type w} {A : C}

omit [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})] in
/-- Let `R` be corepresented by `A`, and let `π : A ⟶ B` and `ρ : A ⟶ E` corepresent the points
killing `a` and the points killing `b`. If `x ↦ (F(π) x, F(ρ) x)` is bijective, then
`ℤ[points killing a] ⊞ ℤ[points killing b] ⟶ ℤ[R]` is an equivalence for `F`: both sides are
projective, and in degree `0` the map is `x ↦ (F(π) x, F(ρ) x)`. -/
private lemma isExtEquivFor_biprod_desc_killing (h : R.CorepresentableBy A) {a b : ι.obj A}
    {B E : C} {π : A ⟶ B} {ρ : A ⟶ E} (hπ : ι.map π a = 0)
    (hπu : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f)
    (hρ : ι.map ρ b = 0)
    (hρu : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f b = 0 → ∃! g : E ⟶ B', ρ ≫ g = f)
    (hbij : Function.Bijective fun x : F.obj A ↦ (F.map π x, F.map ρ x)) :
    IsExtEquivFor.{t} F (biprod.desc (Functor.whiskerRight (h.killing ι a).ι AddCommGrpCat.free)
      (Functor.whiskerRight (h.killing ι b).ι AddCommGrpCat.free)) := by
  set U := h.killing ι a
  set V := h.killing ι b
  let eU : U.toFunctor.CorepresentableBy B := h.killingCorepresentableBy ι hπ hπu
  let eV : V.toFunctor.CorepresentableBy E := h.killingCorepresentableBy ι hρ hρu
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
        fun x ↦ (F.map π x, F.map ρ x) := funext fun x ↦ Prod.ext
      (by simpa [P, Q, α] using
        h.freeHomAddEquiv_killingCorepresentableBy_whiskerRight_comp ι hπ hπu F x)
      (by simpa [P, Q, α] using
        h.freeHomAddEquiv_killingCorepresentableBy_whiskerRight_comp ι hρ hρu F x)
    rwa [hfun]

/-- Let `F` have partitions for `ι`, and let `R` be corepresented by `A`. For an idempotent `e` of
`ι A`, the inclusion into `R` of the points killing `e` or killing `1 - e` is an equivalence
for `F`. -/
theorem HasPartitions.isExtEquivFor_killing_sup (hF : HasPartitions ι F)
    (h : R.CorepresentableBy A) {e : ι.obj A} (he : IsIdempotentElem e) :
    IsExtEquivFor.{t} F
      (Functor.whiskerRight (h.killing ι e ⊔ h.killing ι (1 - e)).ι AddCommGrpCat.free) := by
  by_cases h1 : e = 1
  · have htop : h.killing ι e ⊔ h.killing ι (1 - e) = ⊤ := by
      rw [h1, sub_self, h.killing_zero, sup_top_eq]
    rw [htop]
    exact isExtEquivFor_of_isIso _
  by_cases h0 : e = 0
  · have htop : h.killing ι e ⊔ h.killing ι (1 - e) = ⊤ := by
      rw [h0, h.killing_zero, top_sup_eq]
    rw [htop]
    exact isExtEquivFor_of_isIso _
  -- The two halves are corepresented by the cuts `π` (killing `e`) and `ρ` (killing `1 - e`).
  obtain ⟨B, π, hπ, hπs, hπk, hπu⟩ := hF.exists_quotient he h1
  obtain ⟨E, ρ, hρ, hρs, hρk, hρu⟩ :=
    hF.exists_quotient he.one_sub fun h' ↦ h0 (by simpa using h')
  set U := h.killing ι e
  set V := h.killing ι (1 - e)
  -- Mayer–Vietoris: the intersection kills `1`, so its rings and its cohomology vanish.
  have hg : IsExtEquivFor.{t} F (U.mayerVietorisShortComplex V).g := by
    refine isExtEquivFor_g_of_shortExact (U.shortExact_mayerVietorisShortComplex V) fun n ↦
      hF.subsingleton_ext_free_of_subsingleton_ring (U ⊓ V).toFunctor (fun D r ↦ ?_) n
    obtain ⟨hrU, hrV⟩ := r.property
    rw [mem_killing_iff] at hrU hrV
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
  exact isExtEquivFor_biprod_desc_killing h hπ hπu hρ hρu
    (hF.bijective_prod π ρ (bijective_prod_of_isIdempotentElem (ι.map π).hom (ι.map ρ).hom
      he hπ hρ hπs hρs hπk hρk))

/-- Let `F` have partitions for `ι`, and let `R` be corepresented by `A`. For an idempotent `e` of
`ι A`, the points of `R` whose map out of `A` kills `e` or kills `1 - e` form a subfunctor dense
for `F`. -/
theorem HasPartitions.isDenseFor_killing_sup (hF : HasPartitions ι F)
    (h : R.CorepresentableBy A) {e : ι.obj A} (he : IsIdempotentElem e) :
    (h.killing ι e ⊔ h.killing ι (1 - e)).IsDenseFor.{t} F := by
  refine (Subfunctor.isDenseFor_iff_forall_isExtEquivFor _).2 fun R' _ y ↦ ?_
  have hpre : (h.killing ι e ⊔ h.killing ι (1 - e)).preimage y =
      (h.killing ι e).preimage y ⊔ (h.killing ι (1 - e)).preimage y := rfl
  rw [hpre, h.preimage_killing ι R'.corepresentableBy, h.preimage_killing ι R'.corepresentableBy,
    map_sub, map_one]
  exact hF.isExtEquivFor_killing_sup R'.corepresentableBy (he.map _)

end Partition

section Descent

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [∀ X : C ⥤ Type (max u v w), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {κ : C ⥤ CommRingCat.{w'}}

/-- Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be such that any `a, b` in `κ A` have an
idempotent `e` of `ι A` with `a ∣ η e * b` and `b ∣ (1 - η e) * a`. If `R` is corepresented by `A`
and `V ⊆ R` is Zariski-locally everything for `κ`, then the points killing `1` in `κ`, together
with `V`, form a dense subfunctor. -/
theorem HasPartitions.isDenseFor_killing_one_sup (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hcomp : ∀ (A : C) (a b : κ.obj A), ∃ e : ι.obj A,
      IsIdempotentElem e ∧ a ∣ η.app A e * b ∧ b ∣ (1 - η.app A e) * a)
    {R : C ⥤ Type (max u v w)} {A : C} (h : R.CorepresentableBy A) {V : Subfunctor R}
    (hV : V.IsZariskiLocallyTop κ) : (h.killing κ 1 ⊔ V).IsDenseFor.{t} F := by
  -- The `a` for which the points killing `a`, together with `V`, are dense form an ideal.
  let I : Ideal (κ.obj A) :=
    { carrier := {a | (h.killing κ a ⊔ V).IsDenseFor.{t} F}
      add_mem' := fun {a b} ha hb ↦ (Subfunctor.IsDenseFor.inf ha hb).mono fun B r ⟨hra, hrb⟩ ↦ by
        rcases hra with hra | hra
        · rcases hrb with hrb | hrb
          · exact Or.inl (h.killing_inf_le_add κ a b B ⟨hra, hrb⟩)
          · exact Or.inr hrb
        · exact Or.inr hra
      zero_mem' := by
        change (h.killing κ 0 ⊔ V).IsDenseFor.{t} F
        rw [h.killing_zero, top_sup_eq]
        exact Subfunctor.isDenseFor_top R
      smul_mem' := fun c a ha ↦
        Subfunctor.IsDenseFor.mono ha (sup_le_sup_right (h.killing_le_mul κ c a) V) }
  -- No maximal ideal `m` contains `I`: take `g ∉ m` whose inversion puts the universal point in
  -- `V`, and an idempotent `e` with `η e ∉ m` divisible by `g`; then `η e ∈ I`.
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨g, hg, hgV⟩ := (Subfunctor.isZariskiLocallyTop_iff _ _).1 hV A (h.homEquiv (𝟙 A)) m hm
    obtain ⟨e, he_m, he, hge⟩ :=
      exists_dvd_map_idempotent_of_notMem (η.app A).hom (hcomp A) hm hg
    refine he_m (hIm ?_)
    change (h.killing κ (η.app A e) ⊔ V).IsDenseFor.{t} F
    refine (hF.isDenseFor_killing_sup h he).mono fun B r hr ↦ ?_
    rcases hr with hr | hr
    · refine Or.inl ?_
      rw [mem_killing_iff] at hr ⊢
      rw [← NatTrans.naturality_apply, hr, map_zero]
    · refine Or.inr ?_
      rw [mem_killing_iff, map_sub, map_one, sub_eq_zero] at hr
      have hunit : IsUnit (κ.map (h.homEquiv.symm r) g) := by
        refine isUnit_of_dvd_one ?_
        rw [← map_one (η.app B).hom, hr, NatTrans.naturality_apply]
        exact map_dvd (κ.map (h.homEquiv.symm r)).hom hge
      have hrV := hgV B (h.homEquiv.symm r) hunit
      rwa [← h.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at hrV
  have h1I : (1 : κ.obj A) ∈ I := hI ▸ Submodule.mem_top
  exact h1I

/-- Let `F` have partitions for `ι`, and let `η : ι ⟶ κ` be injective at each object. For `R`
corepresented by `A` and any `V ⊆ R`, the subfunctor `V` is dense in the union of `V` with the
points killing `1` in `κ`: over a point of the union in `V` there is nothing to show, and over a
point killing `1` all rings vanish. -/
theorem HasPartitions.isDenseFor_preimage_killing_one_sup (hF : HasPartitions ι F) (η : ι ⟶ κ)
    (hη : ∀ A : C, Function.Injective (η.app A)) {R : C ⥤ Type (max u v w)} {A : C}
    (h : R.CorepresentableBy A) (V : Subfunctor R) :
    (V.preimage (h.killing κ 1 ⊔ V).ι).IsDenseFor.{t} F := by
  rw [Subfunctor.isDenseFor_iff_forall_isExtEquivFor]
  intro R' _ y'
  let h' := R'.corepresentableBy
  have hr' {D : C} (r' : R'.obj D) :
      r' = R'.map (h'.homEquiv.symm r') (h'.homEquiv (𝟙 _)) := by
    rw [← h'.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rcases (y'.app _ (h'.homEquiv (𝟙 _))).property with hp | hp
  · -- The universal point kills `1`: every ring under it is zero.
    have hz (D : C) (r' : R'.obj D) : Subsingleton (ι.obj D) := by
      have hk : (y'.app D r').val ∈ (h.killing κ 1).obj D := by
        rw [hr' r', NatTrans.naturality_apply]
        exact (h.killing κ 1).map _ hp
      rw [mem_killing_iff, map_one] at hk
      refine subsingleton_of_zero_eq_one (hη D ?_)
      rw [map_zero, map_one, hk]
    exact isExtEquivFor_of_subsingleton _
      (hF.subsingleton_ext_free_of_subsingleton_ring R' hz)
      (hF.subsingleton_ext_free_of_subsingleton_ring _ fun D r ↦ hz D r.val)
  · -- The universal point lies in `V`: so does every point.
    have htop : (V.preimage (h.killing κ 1 ⊔ V).ι).preimage y' = ⊤ := by
      refine eq_top_iff.2 fun D r' _ ↦ ?_
      change (y'.app D r').val ∈ V.obj D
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
  (hF.isDenseFor_killing_one_sup η hcomp h hV).trans
    (hF.isDenseFor_preimage_killing_one_sup η hη h V)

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
  have hd := hF.isDenseFor_of_isZariskiLocallyTop η hη hcomp R.corepresentableBy (hU.preimage y)
  have hy := (Subfunctor.isDenseFor_iff_forall_isExtEquivFor _).1 hd (𝟙 R)
  rw [Subfunctor.preimage_id] at hy
  exact hy

end Descent

end CategoryTheory
