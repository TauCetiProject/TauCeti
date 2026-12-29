/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ReflectsIsomorphisms

/-!
# Fpqc descent in the category `Ell/B`

This file states descent of elliptic curves along fpqc covers as descent of arrows and of objects of
the category `Ell/B` of elliptic curves over `B`-schemes.

* **Arrows.** An arrow of `Ell/B` whose morphism of bases is an fpqc cover is an effective
  epimorphism (`TauCeti.AlgebraicGeometry.EllObj.effectiveEpi_of_isFpqcCover_base`).
* **Objects.** Let `V` be an object of `Ell/B` and `p : V.base ⟶ M` an fpqc cover over `B`. A
  descent datum for `V` relative to `p` is given here as a transitive relation on the arrows
  `X ⟶ V`, stable under composition, such that an arrow `f` is related to exactly one arrow over
  each morphism `X.base ⟶ V.base` with the same composite to `M` as `f.base`, and to no other arrow.
  Every such datum is effective: `V` is the pull-back of an elliptic curve over `M`, along an arrow
  whose composites with related arrows are equal
  (`TauCeti.AlgebraicGeometry.EllObj.exists_hom_base_eq_and_comp_eq`).

Descent data are used in this form because they are immediate for a rigid moduli problem: given a
structure on `V`, two arrows `X ⟶ V` with the same composite to `M` are related if they pull it back
to the same structure on `X`, and rigidity gives the uniqueness.

Coverings of bases can be refined locally, for every Grothendieck topology on schemes: a condition
on the arrows to `X` which holds locally over the members of a covering of the base of `X` holds
over a single covering (`TauCeti.AlgebraicGeometry.EllObj.exists_mem_of_forall_exists`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.7.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.DescentDatum

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

variable {B : Scheme.{u}} {X Y Z V : EllObj B}

/-! ### Coverings of the base -/

/-- **Coverings can be refined locally.** Let `J` be a Grothendieck topology on schemes and `p` a
condition on the arrows of `Ell/B` to `X = (E/S)`. If, for every arrow `f : Y ⟶ X` over a member of
a covering of `S`, the arrows `g ≫ f` satisfy `p` for all `g` over the members of a covering of the
base of `Y`, then `p` holds for all arrows over the members of a single covering of `S`. -/
theorem exists_mem_of_forall_exists {J : GrothendieckTopology Scheme.{u}}
    {p : ∀ ⦃Y : EllObj B⦄, (Y ⟶ X) → Prop} {R : Sieve X.base} (hR : R ∈ J X.base)
    (h : ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base → ∃ R' ∈ J Y.base,
      ∀ ⦃Z : EllObj B⦄ (g : Z ⟶ Y), R' g.base → p (g ≫ f)) :
    ∃ R' ∈ J X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R' f.base → p f := by
  choose R' hR' hp using fun T (k : T ⟶ X.base) (hk : R k) ↦
    h (X.baseChangeFunctorHom (Over.mk k)) (by rwa [baseChangeFunctorHom_base])
  refine ⟨Sieve.bind R fun T k hk ↦ R' T k hk, GrothendieckTopology.bind_covering _ hR
    fun T k hk ↦ hR' T k hk, fun Y f hf ↦ ?_⟩
  obtain ⟨T, g, k, hk, hg, hgk⟩ := hf
  -- the base of the base change of `X` along `k` is `T` by definition
  let g' : Y.base ⟶ (X.baseChangeFunctor.obj (Over.mk k)).base := g
  have hg' : g' ≫ (X.baseChangeFunctorHom (Over.mk k)).base = f.base := by
    rw [baseChangeFunctorHom_base]
    exact hgk
  rw [← Hom.lift_comp (X.baseChangeFunctorHom (Over.mk k)) f g' hg']
  exact hp T k hk _ (by rw [Hom.lift_base]; exact hg)

/-! ### Descent of arrows -/

/-- An arrow of `Ell/B` whose morphism of bases is an fpqc cover is an fpqc cover on total
spaces. -/
theorem isFpqcCover_total (p : Y ⟶ X) [IsFpqcCover p.base] : IsFpqcCover p.total :=
  MorphismProperty.of_isPullback (P := @IsFpqcCover) p.isPullback.flip ‹_›

/-- **Descent of arrows of `Ell/B`.** An arrow `p : Y ⟶ X` of `Ell/B` whose morphism of bases is an
fpqc cover is an effective epimorphism of `Ell/B`: an arrow `Y ⟶ Z` which coequalizes all pairs
of arrows coequalized by `p` factors uniquely through `p`. -/
theorem effectiveEpi_of_isFpqcCover_base (p : Y ⟶ X) [IsFpqcCover p.base] : EffectiveEpi p := by
  have := isFpqcCover_total p
  have desc {Z : EllObj B} (k : Y ⟶ Z) (hk : ∀ {W : EllObj B} (g₁ g₂ : W ⟶ Y),
      g₁ ≫ p = g₂ ≫ p → g₁ ≫ k = g₂ ≫ k) : ∃ l : X ⟶ Z, p ≫ l = k := by
    have hb {T : Scheme.{u}} (g₁ g₂ : T ⟶ Y.base) (h : g₁ ≫ p.base = g₂ ≫ p.base) :
        g₁ ≫ k.base = g₂ ≫ k.base := by
      obtain ⟨W, e, k₁, k₂, rfl, rfl, hk'⟩ := exists_comp_eq_comp p p g₁ g₂ h
      rw [Category.assoc, Category.assoc, ← comp_base, ← comp_base, hk _ _ hk']
    have ht {T : Scheme.{u}} (g₁ g₂ : T ⟶ Y.curve.carrier) (h : g₁ ≫ p.total = g₂ ≫ p.total) :
        g₁ ≫ k.total = g₂ ≫ k.total := by
      obtain ⟨W, k₁, k₂, hk', H⟩ := exists_isPullback_total p p
      obtain ⟨y, rfl, rfl⟩ := H.exists_lift g₁ g₂ h
      rw [Category.assoc, Category.assoc, ← comp_total, ← comp_total, hk _ _ hk']
    have hb' : p.base ≫ EffectiveEpi.desc p.base k.base hb = k.base := EffectiveEpi.fac _ _ _
    have ht' : p.total ≫ EffectiveEpi.desc p.total k.total ht = k.total := EffectiveEpi.fac _ _ _
    have : (Over.pullback p.base).ReflectsIsomorphisms := reflectsIsomorphisms_pullback p.base
    exact ⟨{
      base := EffectiveEpi.desc p.base k.base hb
      base_structureMap := by simp [← cancel_epi p.base, reassoc_of% hb']
      total := EffectiveEpi.desc p.total k.total ht
      isPullback := .of_left_of_reflectsIsomorphisms (by rw [hb', ht']; exact k.isPullback)
        p.isPullback (by
          rw [← cancel_epi p.total, reassoc_of% ht', k.total_structureMap,
            p.total_structureMap_assoc, hb'])
      zero_total := by
        rw [← cancel_epi p.base, ← p.zero_total_assoc, ht', k.zero_total, reassoc_of% hb'] },
      hom_ext ht'⟩
  have : Epi p := ⟨fun f g h ↦ hom_ext ((cancel_epi p.total).1 (congrArg Hom.total h))⟩
  exact ⟨⟨{
    desc k hk := (desc k hk).choose
    fac k hk := (desc k hk).choose_spec
    uniq k hk m hm := (cancel_epi p).1 (hm.trans (desc k hk).choose_spec.symm) }⟩⟩

/-! ### Descent of objects -/

section Object

variable {M : Scheme.{u}} {p : V.base ⟶ M} {r : ∀ ⦃X : EllObj B⦄, (X ⟶ V) → (X ⟶ V) → Prop}

/-- Every point `x` of the total space of `V` is the image, under an arrow `f : Y ⟶ V`, of a section
`y` of an elliptic curve over the source of `x`. -/
private theorem exists_section_total_eq {T : Scheme.{u}} (x : T ⟶ V.curve.carrier) :
    ∃ (Y : EllObj B) (e : T ≅ Y.base) (f : Y ⟶ V) (y : T ⟶ Y.curve.carrier),
      y ≫ f.total = x ∧ y ≫ Y.curve.structureMap = e.hom :=
  have h := (V.baseChangeFunctorHom (Over.mk (x ≫ V.curve.structureMap))).isPullback
  ⟨_, .refl _, _, h.lift x (𝟙 T) (by
    rw [baseChangeFunctorHom_base]; exact (Category.id_comp _).symm),
    h.lift_fst _ _ _, h.lift_snd _ _ _⟩

variable (htrans : ∀ ⦃X : EllObj B⦄ (f g h : X ⟶ V), r f g → r g h → r f h)
  (hcomp : ∀ ⦃W X : EllObj B⦄ (g : W ⟶ X) {f f' : X ⟶ V}, r f f' → r (g ≫ f) (g ≫ f'))
  (hex : ∀ ⦃X : EllObj B⦄ (f : X ⟶ V) (e : X.base ⟶ V.base), f.base ≫ p = e ≫ p ↔
    ∃ f' : X ⟶ V, r f f' ∧ f'.base = e)
  (huniq : ∀ ⦃X : EllObj B⦄ {f f' : X ⟶ V}, r f f' → f.base = f'.base → f = f')

include htrans hex huniq in
/-- A transitive relation with exactly one arrow related to `f` over each admissible morphism of
bases is an equivalence relation. -/
private theorem equivalence_of_trans (X : EllObj B) : Equivalence (@r X) := by
  have hrefl (f : X ⟶ V) : r f f := by
    obtain ⟨f', hf, hb⟩ := (hex f f.base).1 rfl
    rwa [← huniq hf hb.symm] at hf
  refine ⟨hrefl, fun {f f'} h ↦ ?_, htrans _ _ _⟩
  obtain ⟨f'', hf, hb⟩ := (hex f' f.base).1 ((hex f _).2 ⟨f', h, rfl⟩).symm
  rwa [← huniq (htrans _ _ _ h hf) hb.symm] at hf

include hex in
/-- **Moving a point to another fibre.** Let `x` be a point of the total space of `V` and `s` a
point of the base with the same image in `M`. Then `x` is the image, under an arrow `f : Y ⟶ V`, of
a section `y` of an elliptic curve over the source of `x`, and some arrow `f'` related to `f` lies
over `s`. The point `f' y` is the point `x` moved to the fibre over `s`. -/
private theorem exists_related_section {T : Scheme.{u}} (s : T ⟶ V.base) (x : T ⟶ V.curve.carrier)
    (h : s ≫ p = x ≫ V.curve.structureMap ≫ p) :
    ∃ (Y : EllObj B) (e : T ≅ Y.base) (f f' : Y ⟶ V) (y : T ⟶ Y.curve.carrier), r f f' ∧
      y ≫ f.total = x ∧ y ≫ Y.curve.structureMap = e.hom ∧ e.hom ≫ f'.base = s := by
  obtain ⟨Y, e, f, y, hy, hye⟩ := exists_section_total_eq x
  obtain ⟨f', hf, hf'⟩ := (hex f (e.inv ≫ s)).1 (by
    rw [← cancel_epi e.hom, ← reassoc_of% hye, ← f.total_structureMap_assoc, reassoc_of% hy,
      Category.assoc, e.hom_inv_id_assoc, h])
  exact ⟨Y, e, f, f', y, hf, hy, hye, by rw [hf', e.hom_inv_id_assoc]⟩

include htrans hcomp hex huniq

/-- The action on the total space of `V` attached to the relation `r`: the point `s` of the base
moves the point `f y` to `f' y`, where `f'` is the arrow over `s` related to `f`. -/
private theorem exists_act : ∃ act : pullback p (V.curve.structureMap ≫ p) ⟶ V.curve.carrier,
    ∀ {T : Scheme.{u}} {Y : EllObj B} (y : T ⟶ Y.curve.carrier) {f f' : Y ⟶ V}, r f f' →
      ∀ (k : T ⟶ pullback p (V.curve.structureMap ≫ p)),
        k ≫ pullback.fst _ _ = y ≫ Y.curve.structureMap ≫ f'.base →
        k ≫ pullback.snd _ _ = y ≫ f.total → k ≫ act = y ≫ f'.total := by
  have hr := equivalence_of_trans htrans hex huniq
  -- the universal point of the total space of `V`, as a section `x` of the object `X`
  obtain ⟨X, e, g, g', x, hg, hx, hxe, hg'⟩ := exists_related_section hex _ _
    (pullback.condition (f := p) (g := V.curve.structureMap ≫ p))
  have hge : e.hom ≫ g.base = pullback.snd p _ ≫ V.curve.structureMap := by
    rw [← hx, Category.assoc, g.total_structureMap, reassoc_of% hxe]
  refine ⟨x ≫ g'.total, fun {T Y} y f f' hf k hk₁ hk₂ ↦ ?_⟩
  -- pull everything back to the source `T` of `y`, where `y` becomes a section `z` of `W`
  obtain ⟨W, i, w, z, hz, hzi⟩ := exists_section_total_eq (V := Y) y
  have hwi : i.hom ≫ w.base = y ≫ Y.curve.structureMap := by
    rw [← hz, Category.assoc, w.total_structureMap, reassoc_of% hzi]
  let m : W ⟶ X := Hom.lift g (w ≫ f) (i.inv ≫ k ≫ e.hom) (by
    rw [← cancel_epi i.hom, comp_base, reassoc_of% hwi, ← f.total_structureMap, ← reassoc_of% hk₂]
    simp [hge])
  have hm : m ≫ g = w ≫ f := Hom.lift_comp _ _ _ _
  have hmb : m.base = i.inv ≫ k ≫ e.hom := Hom.lift_base _ _ _ _
  have hm' : m ≫ g' = w ≫ f' := huniq
    ((hr W).trans ((hr W).symm (hcomp m hg)) (hm ▸ hcomp w hf)) (by
      rw [← cancel_epi i.hom, comp_base, comp_base, reassoc_of% hwi, ← hk₁, hmb]
      simp [hg'])
  have hkx : k ≫ x = z ≫ m.total := g.isPullback.hom_ext
    (by rw [Category.assoc, hx, hk₂, Category.assoc, ← comp_total, hm, comp_total, reassoc_of% hz])
    (by rw [Category.assoc, hxe, Category.assoc, m.total_structureMap, reassoc_of% hzi, hmb]; simp)
  rw [reassoc_of% hkx, ← comp_total, hm', comp_total, reassoc_of% hz]

/-- The descent datum on the elliptic curve of `V` attached to the relation `r`: the point `s` of
the base moves the point `f y` to `f' y`, where `f'` is the arrow over `s` related to `f`. -/
private theorem exists_descentDatum : ∃ D : DescentDatum p (Over.mk V.curve.structureMap),
    ∀ {T : Scheme.{u}} {Y : EllObj B} (y : T ⟶ Y.curve.carrier) {f f' : Y ⟶ V}, r f f' →
      ∀ {s : T ⟶ V.base} {x : T ⟶ V.curve.carrier} (h : s ≫ p = x ≫ V.curve.structureMap ≫ p),
        s = y ≫ Y.curve.structureMap ≫ f'.base → x = y ≫ f.total → D.smul s x h = y ≫ f'.total := by
  obtain ⟨act, hact⟩ := exists_act htrans hcomp hex huniq
  refine ⟨{
    act := act
    act_hom := ?_
    lift_act := ?_
    act_assoc := ?_ }, fun y f f' hf s x h hs hx ↦ ?_⟩
  · obtain ⟨Y, e, f, f', y, hf, hy, hye, hf'⟩ := exists_related_section hex _ _
      (pullback.condition (f := p) (g := V.curve.structureMap ≫ p))
    have h := hact y hf (𝟙 _) (by rw [reassoc_of% hye, hf', Category.id_comp]) (by simp [hy])
    rw [Category.id_comp] at h
    have h' : act ≫ V.curve.structureMap = pullback.fst _ _ := by
      rw [h, Category.assoc, f'.total_structureMap, reassoc_of% hye, hf']
    exact h'
  · have hr := equivalence_of_trans htrans hex huniq V
    refine (hact (𝟙 _) (hr.refl (𝟙 V)) _ ?_ ?_).trans ?_ <;> simp
  · -- a point `(s₁, (s₂, x))`: move `x` to the fibre over `s₂`, and then to the fibre over `s₁`
    let q := pullback p (pullback.fst p (V.curve.structureMap ≫ p) ≫ p)
    let s₁ : q ⟶ V.base := pullback.fst _ _
    let s₂ : q ⟶ V.base := pullback.snd _ _ ≫ pullback.fst _ _
    have h₁₂ : s₁ ≫ p = s₂ ≫ p := by simp [s₁, s₂, pullback.condition]
    obtain ⟨Y, e, f, f₂, y, hf₂, hy, hye, hfb₂⟩ := exists_related_section hex s₂
      (pullback.snd _ _ ≫ pullback.snd _ _) (by simp [s₂, pullback.condition])
    obtain ⟨f₁, hf₁, hfb₁⟩ := (hex f₂ (e.inv ≫ s₁)).1 (by
      rw [(Iso.eq_inv_comp e).2 hfb₂]
      simpa only [Category.assoc] using e.inv ≫= h₁₂.symm)
    have h₂ : pullback.snd p (pullback.fst p (V.curve.structureMap ≫ p) ≫ p) ≫ act =
        y ≫ f₂.total :=
      hact y hf₂ _ (by rw [reassoc_of% hye, hfb₂]) hy.symm
    refine (hact y hf₁ _ ?_ ?_).trans (hact y (htrans _ _ _ hf₂ hf₁) _ ?_ ?_).symm
    · rw [reassoc_of% hye, hfb₁]; simp [s₁]
    · exact (pullback.lift_snd _ _ _).trans h₂
    · rw [reassoc_of% hye, hfb₁]; simp [s₁]
    · exact (pullback.lift_snd _ _ _).trans hy.symm
  · exact (smul_def _ h).trans <|
      hact y hf _ ((pullback.lift_fst _ _ _).trans hs) ((pullback.lift_snd _ _ _).trans hx)

/-- **Effective descent in `Ell/B`.** Let `V` be an object of `Ell/B`, let `M` be a `B`-scheme and
let `p : V.base ⟶ M` be an fpqc cover over `B`. Suppose given a transitive relation `r` on the
arrows from every object of `Ell/B` to `V`, stable under composition. Suppose that a morphism `e`
from the base of `X` to that of `V` has the same composite to `M` as the morphism of bases of an
arrow `f : X ⟶ V` exactly when some arrow over `e` is related to `f`, and that related arrows with
the same morphism of bases are equal. (Then `r` is an equivalence relation.)
Then `V` descends to `M`: there are an elliptic curve `E` over `M` and an arrow `q : V ⟶ (E/M)` of
`Ell/B` over `p` whose composites with related arrows are equal. -/
theorem exists_hom_base_eq_and_comp_eq [IsFpqcCover p] (m : M ⟶ B) (hp : p ≫ m = V.structureMap) :
    ∃ (E : EllipticCurveGeom M) (q : V ⟶ ⟨M, m, E⟩), q.base = p ∧
      ∀ ⦃X : EllObj B⦄ {f f' : X ⟶ V}, r f f' → f ≫ q = f' ≫ q := by
  obtain ⟨D, hD⟩ := exists_descentDatum htrans hcomp hex huniq
  -- the datum preserves the zero section, since arrows of `Ell/B` do
  obtain ⟨E, φ, hφ, hφz⟩ := V.curve.exists_baseChange_hom_isIso D (by
    let X := V.baseChangeFunctor.obj (Over.mk (pullback.snd p p))
    let f : X ⟶ V := V.baseChangeFunctorHom (Over.mk (pullback.snd p p))
    have hf : f.base = pullback.snd p p := baseChangeFunctorHom_base _
    obtain ⟨f', hff', hf'⟩ := (hex f (pullback.fst p p)).1 (by
      rw [hf]
      exact pullback.condition.symm)
    -- the base of `X` is `pullback p p` by definition
    exact (hD X.curve.zero hff' _ (hf'.symm.trans (X.curve.zero_comp_assoc _).symm)
      ((congrArg (· ≫ V.curve.zero) hf.symm).trans f.zero_total.symm)).trans
        (f'.zero_total.trans (congrArg (· ≫ V.curve.zero) hf')))
  let ψ : V.curve.carrier ⟶ pullback E.structureMap p := φ.inv.hom.left
  have hψ : φ.hom.left ≫ ψ = 𝟙 _ := by simp [ψ, ← Over.comp_left]
  have hψ' : φ.hom.left ≫ V.curve.structureMap = pullback.snd E.structureMap p := Over.w φ.hom
  let q : V ⟶ ⟨M, m, E⟩ :=
    { base := p
      base_structureMap := hp
      total := ψ ≫ pullback.fst _ _
      isPullback := (IsPullback.of_hasPullback E.structureMap p).of_iso (asIso φ.hom.left)
        (.refl _) (.refl _) (.refl _) (by simp [reassoc_of% hψ]) (by simp [hψ']) (by simp) (by simp)
      zero_total := by
        rw [← hφz, Category.assoc, reassoc_of% hψ]
        exact pullbackSection_fst _ _ _ _ }
  refine ⟨E, q, rfl, fun X f f' h ↦ hom_ext ?_⟩
  have hb : f'.base ≫ p = f.base ≫ p := ((hex f _).2 ⟨f', h, rfl⟩).symm
  have hs : (X.curve.structureMap ≫ f'.base) ≫ p = f.total ≫ V.curve.structureMap ≫ p := by
    rw [Category.assoc, hb, f.total_structureMap_assoc]
  have h₁ := hD (𝟙 _) h hs (Category.id_comp _).symm (Category.id_comp _).symm
  have h₂ := φ.inv.smul_comp_assoc hs (pullback.fst E.structureMap p)
  rw [h₁, Category.id_comp] at h₂
  exact ((h₂.trans (baseChange_smul_fst _)).trans (Category.assoc _ _ _)).symm

end Object

end TauCeti.AlgebraicGeometry.EllObj
