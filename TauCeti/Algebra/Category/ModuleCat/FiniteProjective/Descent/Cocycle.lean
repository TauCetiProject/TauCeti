/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
import TauCeti.CategoryTheory.Sites.Descent.Representation.Basic
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Additive cocycles and effective descent of extensions

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. Assume that finite projective modules satisfy effective descent along `f` and that an
ideal of `R(S)` generating the unit ideal in every `R(X i)` is the unit ideal. Then each additive
cocycle along `f` with values in `R` is a coboundary (`TauCeti.HasScalarGluing.splitsCocycles`).
Descend the free modules of rank two with unipotent transitions given by the cocycle. Unit-ideal
detection makes the descended projection onto `R(S)` surjective, so it splits. Scalar gluing
supplies degree-zero exactness. No higher Čech exactness is assumed.

## Main statements

* `TauCeti.SplitsCocycles.exists_eq_restrict_sub`: if additive cocycles with values in `R` are
  coboundaries, then so are additive cocycles with values in a finite projective module over `R(S)`.
* `TauCeti.HasScalarGluing.splitsCocycles`: effective descent and unit-ideal detection imply that
  every additive cocycle is a coboundary.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/Cocycle.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 and Corollary 4.4.
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapCompIso mapCompIso_eq_compIso)
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open CategoryTheory.Pseudofunctor.DescentData (objIsoApp objIsoApp_comm)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {ι : Type t} {S : C} {X : ι → C}

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}} {f : ∀ i, X i ⟶ S}

/-- If additive cocycles with values in `R` are coboundaries, then so are additive cocycles with
values in the restrictions of a finite projective module `N` over `S`. -/
theorem _root_.TauCeti.SplitsCocycles.exists_eq_restrict_sub (h : SplitsCocycles R f)
    (N : Fiber R S)
    (y : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      carrier (pullbackObj q N))
    (hnat : ∀ ⦃Y Z : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) (g : Z ⟶ Y) (q' : Z ⟶ S) (hq : g ≫ q = q'),
      y q' (g ≫ u) (g ≫ v) (by simp [hu, hq]) (by simp [hv, hq]) =
        restrict q g q' hq N (y q u v hu hv))
    (hadd : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) (hw : w ≫ f k = q),
      y q u w hu hw = y q u v hu hv + y q v w hv hw) :
    ∃ z : ∀ i, carrier (pullbackObj (f i) N),
      ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
        (hv : v ≫ f j = q),
      y q u v hu hv = restrict (f j) v q hv N (z j) - restrict (f i) u q hu N (z i) := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis N
  -- The coordinates of `y` are additive cocycles.
  choose z hz using fun a ↦ h.exists_eq_sub
    (fun Y q i j u v hu hv ↦ functional q (l a) (y q u v hu hv))
    (fun Y Z q i j u v hu hv g q' hq ↦ by rw [hnat q u v hu hv g q' hq, functional_restrict])
    fun Y q i j k u v w hu hv hw ↦ by rw [hadd q u v w hu hv hw, map_add]
  refine ⟨fun i ↦ ∑ a, z a i • oneTmul (f i) N (e a), fun Y q i j u v hu hv ↦ ?_⟩
  rw [← hl q (y q u v hu hv)]
  simp only [map_sum, LinearMap.map_smulₛₗ, restrict_oneTmul, hz _ q u v hu hv, sub_smul,
    Finset.sum_sub_distrib]

/-! ### Descent data twisted by a cocycle -/

section Twist

variable {N : Fiber R S} (e : carrier N) (l : carrier N →ₗ[R.obj (op S)] R.obj (op S))

/-- The endomorphism `1 + c (e ⊗ l)` of the restriction of `N`. -/
private noncomputable def shear {Y : C} (q : Y ⟶ S) (c : R.obj (op Y)) :
    pullbackObj q N ⟶ pullbackObj q N :=
  homOfLinearMap (LinearMap.transvection (functional q l) (c • oneTmul q N e))

private theorem linearMap_shear {Y : C} (q : Y ⟶ S) (c : R.obj (op Y)) (z) :
    linearMap (shear e l q c) z = z + (c * functional q l z) • oneTmul q N e := by
  rw [shear, linearMap_homOfLinearMap, LinearMap.transvection.apply, smul_smul, mul_comm]

variable {e l}

private theorem shear_comp (hle : l e = 0) {Y : C} (q : Y ⟶ S) (c c' : R.obj (op Y)) :
    shear e l q c ≫ shear e l q c' = shear e l q (c' + c) :=
  linearMap_injective <| LinearMap.ext fun z ↦ by
    simp only [linearMap_comp_apply, shear, linearMap_homOfLinearMap, add_smul]
    exact LinearMap.transvection.comp_of_left_eq_apply (by simp [hle])

private theorem shear_comp_neg (hle : l e = 0) {Y : C} (q : Y ⟶ S) (c c' : R.obj (op Y))
    (h : c' + c = 0) : shear e l q c ≫ shear e l q c' = 𝟙 (pullbackObj q N) :=
  linearMap_injective <| LinearMap.ext fun z ↦ by simp [shear_comp hle, h, linearMap_shear]

/-- The representation of the additive group of `R` on `N` in which `c` acts by `1 - c (e ⊗ l)`, for
`l e = 0`. With this sign, the twist by `γ` has transition morphisms `1 + γ i j (e ⊗ l)`. -/
private noncomputable def shearRepresentation (hle : l e = 0) :
    (finiteProjectiveOver R).Representation (additivePresheaf R S) :=
  .ofAction N (fun _ q c ↦
      { hom := shear e l q (-(sectionEquiv q c).toAdd)
        inv := shear e l q (sectionEquiv q c).toAdd
        hom_inv_id := shear_comp_neg hle q _ _ (add_neg_cancel _)
        inv_hom_id := shear_comp_neg hle q _ _ (neg_add_cancel _) })
    (fun _ q c c' ↦ Iso.ext <| ((shear_comp hle q _ _).trans <| congrArg (shear e l q) <| by
      rw [map_mul, toAdd_mul, neg_add]).symm)
    fun _ _ k q q' hq c ↦ hom_ext fun x ↦ by
      rw [← restrict_oneTmul q k q' hq, linearMap_pullHom, linearMap_shear, linearMap_shear,
        sectionEquiv_map, ← (R.map k.op).hom.map_neg, map_add, (restrict q k q' hq N).map_smulₛₗ,
        map_mul, functional_restrict, restrict_oneTmul, restrict_oneTmul]

private theorem shearRepresentation_action_hom (hle : l e = 0) {Y : C} (q : Y ⟶ S)
    (c : (additivePresheaf R S).obj (op (Over.mk q))) :
    ((shearRepresentation hle).action q c).hom = shear e l q (-(sectionEquiv q c).toAdd) :=
  congrArg Iso.hom (Pseudofunctor.Representation.ofAction_action N _ _ _ q c)

/-- The transition morphisms of a twist, in terms of `mapCompIso`. -/
private theorem twist_obj_hom_eq {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}} (γ : PresheafOfGroups.OneCocycle G fun i ↦ Over.mk (f i))
    (V : F.Representation G) {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (γ.twist.obj V).hom q u v hu hv = (mapCompIso F (f i) u q hu V.obj).inv ≫
      (V.action q (γ.ev i j (Over.homMk u hu) (Over.homMk v hv))⁻¹).hom ≫
        (mapCompIso F (f j) v q hv V.obj).hom := by
  rw [mapCompIso_eq_compIso, mapCompIso_eq_compIso, ← γ.ev_symm]
  exact γ.twist_obj_hom V q u v hu hv

/-- The components `m i` in the restrictions of `N` of an element of an object `E` which descends
the twist by `γ` satisfy `v^* m j = u^* m i + γ i j l(u^* m i) e`. -/
private theorem restrict_eq_of_twist (hle : l e = 0)
    (γ : PresheafOfGroups.OneCocycle (additivePresheaf R S) fun i ↦ Over.mk (f i)) {E : Fiber R S}
    {α : ∀ i, pullbackObj (f i) E ⟶ pullbackObj (f i) N} {Y : C} (q : Y ⟶ S) {i j : ι}
    (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q)
    (h : pullbackMap u (α i) ≫ (γ.twist.obj (shearRepresentation hle)).hom q u v hu hv =
      ((mapCompIso (finiteProjectiveOver R) (f i) u q hu E).inv ≫
        (mapCompIso (finiteProjectiveOver R) (f j) v q hv E).hom) ≫ pullbackMap v (α j))
    (x : carrier E) :
    restrict (f j) v q hv N (linearMap (α j) (oneTmul (f j) E x)) =
      restrict (f i) u q hu N (linearMap (α i) (oneTmul (f i) E x)) +
        ((sectionEquiv q (γ.ev i j (Over.homMk u hu) (Over.homMk v hv))).toAdd *
          functional q l (restrict (f i) u q hu N (linearMap (α i) (oneTmul (f i) E x)))) •
            oneTmul q N e := by
  have hτ := twist_obj_hom_eq γ (shearRepresentation hle) q u v hu hv
  rw [shearRepresentation_action_hom, map_inv, toAdd_inv, neg_neg] at hτ
  have h1 := linearMap_transition_oneTmul (N := N) (α := α)
    (τ := (mapCompIso (finiteProjectiveOver R) (f i) u q hu N).inv ≫ shear e l q _ ≫
      (mapCompIso (finiteProjectiveOver R) (f j) v q hv N).hom)
    ((congrArg (pullbackMap u (α i) ≫ ·) hτ).symm.trans h) x
  rw [linearMap_comp_apply, linearMap_comp_apply, linearMap_mapCompIso_inv_oneTmul,
    linearMap_shear] at h1
  exact (linearMap_injective_of_isIso _ h1).symm

end Twist

/-- Let `m i` be linear functionals on the restrictions of `E` which take the value `1`, and which
are the restrictions of a function `a` on `E`. If ideals of `R(S)` can be tested on the family, then
there is an element of `E` at which all `m i` have the value `1`. -/
private theorem exists_forall_apply_oneTmul_eq_one {E : Fiber R S}
    (hI : ∀ I : Ideal (R.obj (op S)), (∀ i, I.map (R.map (f i).op).hom = ⊤) → I = ⊤)
    (m : ∀ i, carrier (pullbackObj (f i) E) →ₗ[R.obj (op (X i))] R.obj (op (X i)))
    {a : carrier E → R.obj (op S)} (ha : ∀ x i, (R.map (f i).op).hom (a x) = m i (oneTmul _ E x))
    (hm : ∀ i, ∃ w, m i w = 1) : ∃ x, ∀ i, m i (oneTmul (f i) E x) = 1 := by
  let I : Ideal (R.obj (op S)) := Ideal.span (Set.range a)
  have hI' (i : ι) : I.map (R.map (f i).op).hom = ⊤ := by
    obtain ⟨n, x, l, -, hx⟩ := exists_dualBasis E
    obtain ⟨w, hw⟩ := hm i
    refine (Ideal.eq_top_iff_one _).mpr ?_
    rw [← hw, ← hx (f i) w, map_sum]
    refine sum_mem fun b _ ↦ ?_
    rw [map_smul, ← ha, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩))
  have key (b) (hb : b ∈ I) : ∃ x, ∀ i, (R.map (f i).op).hom b = m i (oneTmul (f i) E x) := by
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨x, rfl⟩ := hb; exact ⟨x, ha x⟩
    | zero => exact ⟨0, fun i ↦ by simp⟩
    | add b b' _ _ hb hb' =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨x', hx'⟩ := hb'
      exact ⟨x + x', fun i ↦ by simp only [map_add, hx, hx']⟩
    | smul c b _ hb =>
      obtain ⟨x, hx⟩ := hb
      exact ⟨c • x, fun i ↦ by
        rw [smul_eq_mul, map_mul, hx, (oneTmul (f i) E).map_smulₛₗ, map_smul, smul_eq_mul]⟩
  obtain ⟨x, hx⟩ := key 1 (hI I hI' ▸ Submodule.mem_top)
  exact ⟨x, fun i ↦ by rw [← hx, map_one]⟩

/-- **Effective descent splits additive cocycles.** Suppose that compatible scalar families
admit lifts, that descent of finite projective modules over `R` along `f` is effective, and
that an ideal of `R(S)` which generates the unit ideal of every `R(X i)` is the unit ideal. Then
every additive cocycle along `f` with values in `R` is a coboundary.

The hypothesis on ideals cannot be omitted. For the covering of the punctured affine plane by the
two basic opens `D(x)` and `D(y)`, and `S` the affine plane, the other hypotheses hold, but the
first cohomology of the punctured plane does not vanish. -/
theorem _root_.TauCeti.HasScalarGluing.splitsCocycles (h : HasScalarGluing R f)
    [((finiteProjectiveOver R).toDescentData f).EssSurj]
    (hI : ∀ I : Ideal (R.obj (op S)), (∀ i, I.map (R.map (f i).op).hom = ⊤) → I = ⊤) :
    SplitsCocycles R f := by
  rw [splitsCocycles_iff]
  intro γ
  let m := ofModuleEquiv S R (R.obj (op S) × R.obj (op S))
  let l₀ := LinearMap.fst _ _ _ ∘ₗ m.toLinearMap
  let l := LinearMap.snd _ _ _ ∘ₗ m.toLinearMap
  have hle : l (m.symm (1, 0)) = 0 := by simp [l]
  have hl₀e : l₀ (m.symm (1, 0)) = 1 := by simp [l₀]
  have hl : l (m.symm (0, 1)) = 1 := by simp [l]
  obtain ⟨E, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := (finiteProjectiveOver R).toDescentData f)
    (γ.twist.obj (shearRepresentation hle))
  let α (i : ι) : pullbackObj (f i) E ≅ pullbackObj (f i) (ofModule S R _) := objIsoApp φ i
  have ht ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) := restrict_eq_of_twist (α := fun i ↦ (α i).hom) hle γ
    q u v hu hv (objIsoApp_comm φ q u v hu hv)
  -- The functional `l` is invariant under the twisted transition maps, so it descends to `E`.
  choose a ha using fun x ↦ hasScalarGluing_iff.mp h
    (fun i ↦ functional (f i) l (linearMap (α i).hom (oneTmul (f i) E x)))
    fun Y i j u v huv ↦ by
      have := congrArg (functional _ l) (ht _ u v rfl huv.symm x)
      rw [map_add, map_smul, functional_oneTmul, hle, map_zero, smul_zero, add_zero,
        functional_restrict, functional_restrict] at this
      exact this.symm
  -- An element `x` of `E` with `l x = 1` splits the extension, and `z i` is its first coordinate.
  obtain ⟨x, hx⟩ := exists_forall_apply_oneTmul_eq_one hI
    (fun i ↦ functional (f i) l ∘ₗ linearMap (α i).hom) ha fun i ↦
      ⟨linearMap (α i).inv (oneTmul (f i) _ (m.symm (0, 1))), by
        rw [LinearMap.comp_apply, ← linearMap_comp_apply, Iso.inv_hom_id, linearMap_id_apply,
          functional_oneTmul, hl, map_one]⟩
  refine ⟨fun i ↦ functional (f i) l₀ (linearMap (α i).hom (oneTmul (f i) E x)),
    fun Y q i j u v hu hv ↦ ?_⟩
  have h₀ := congrArg (functional q l₀) (ht q u v hu hv x)
  have hx' : functional (f i) l (linearMap (α i).hom (oneTmul (f i) E x)) = 1 := hx i
  simp only [map_add, map_smul, functional_oneTmul, hl₀e, map_one, functional_restrict, hx',
    smul_eq_mul, mul_one] at h₀
  rw [h₀, add_sub_cancel_left]

end TauCeti.finiteProjectiveOver
