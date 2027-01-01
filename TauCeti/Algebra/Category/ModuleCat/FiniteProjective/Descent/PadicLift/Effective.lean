/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Invariants
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Effective descent of finite projective modules along a `p`-adic lift

Let `ρ : R ⟶ R'` be a `p`-adic lift of presheaves of commutative rings on a category `C`: the ring
`R'(Y)` is `R(Y) / p`, the ring `R(Y)` is `p`-adically complete, and the torsion condition of
`IsPadicLift` holds. Let `f i : X i ⟶ S` be a family which detects the unit ideal of `R'(S)`.
If finite projective modules over `R'` satisfy effective descent along `f`, then so
do finite projective modules over `R`.

This is the reduction of descent for finite projective modules over Witt vectors to descent for
finite projective modules over the coefficient rings. The proof lifts the module `N` over `R'(S)`
which descends the reduction of a descent datum `D` to a finite projective module `M` over `R(S)`,
and lifts the map from `N` to the invariant elements of the reduction of `D` to a map from `M` to
the invariant elements of `D`. The extension of the latter to the members of the family is an
isomorphism modulo `p`, hence an isomorphism. The obstructions to the lifts are additive cocycles
with values in `R'`. They vanish by effective descent for extensions of `R'` by itself when `f`
detects the unit ideal of `R'(S)`.

## Main statements

* `TauCeti.IsPadicLift.exists_nonempty_toDescentData_obj_iso`: a descent datum is effective if
  its reduction is effective and additive cocycles with values in `R'` split.
* `TauCeti.IsPadicLift.isEquivalence_toDescentData`: descent along `f` for `R'`
  implies descent along `f` for `R` when `f` detects the unit ideal of `R'(S)`.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/PadicLift/Effective.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii).
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.DescentData (mapObjHom objIsoMk)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : (finiteProjectiveOver R).DescentData f}
  {N : Fiber R' S}

/-- Along a `p`-adic lift `ρ : R ⟶ R'`, every finite projective module over `R'(S)` is the reduction
of a finite projective module over `R(S)`. -/
theorem _root_.TauCeti.IsPadicLift.exists_isIso_reduceDesc (hρ : IsPadicLift ρ p) (N : Fiber R' S) :
    ∃ (M : Fiber R S) (g : carrier M →ₛₗ[(ρ.app (op S)).hom] carrier N),
      IsIso (reduceDesc ρ g) := by
  have := hρ.isAdicComplete S
  obtain ⟨P, _, _, _, _, g, hg, hg'⟩ := RingHom.exists_finite_projective_semilinear_lift
    (ρ.app (op S)).hom (hρ.surjective S) (hρ.ker_eq_span S) (carrier N)
  let m := ofModuleEquiv S R P
  refine ⟨ofModule S R P, g.comp m.toLinearMap, isIso_of_bijective _ ⟨?_, fun y ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := reduce_surjective ρ (hρ.surjective S) _ y
    rw [linearMap_reduceDesc_reduce] at hy
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton_smul_top_iff.mp ((hg' (m x)).mp hy)
    have hx : x = (p : R.obj (op S)) • m.symm z :=
      m.injective (by rw [← hz, map_smul, LinearEquiv.apply_symm_apply])
    rw [hx, LinearMap.map_smulₛₗ, map_natCast, hρ.natCast_eq_zero, zero_smul]
  · obtain ⟨x, rfl⟩ := hg y
    exact ⟨reduce ρ _ (m.symm x), by
      rw [linearMap_reduceDesc_reduce, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]⟩

variable
  (e : ((finiteProjectiveOver R').toDescentData f).obj N ≅ ((mapRing ρ).mapDescentData f).obj D)

/-- If invariant elements lift, then a semilinear map `g` from a finite projective module `M` over
`R(S)` to `N` lifts to a family of semilinear maps `M → D i` with invariant values. -/
private theorem _root_.TauCeti.IsPadicLift.exists_isInvariant_family (hρ : IsPadicLift ρ p)
    (hf : SplitsCocycles R' f) {M : Fiber R S} (g : carrier M →ₛₗ[(ρ.app (op S)).hom] carrier N) :
    ∃ s : ∀ i, carrier M →ₛₗ[(R.map (f i).op).hom] carrier (D.obj i),
      ∀ m, IsInvariant D (fun i ↦ s i m) ∧
        ∀ i, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (s i m)) =
          oneTmul (f i) N (g m) := by
  let _ (i : ι) : Module (R.obj (op S)) (carrier (D.obj i)) :=
    Module.compHom _ (R.map (f i).op).hom
  let _ : Module (R.obj (op S)) (carrier N) := Module.compHom _ (ρ.app (op S)).hom
  -- The actions of `R(S)` are those through the ring maps by the definition of `Module.compHom`.
  have hD (i) (a : R.obj (op S)) (x : carrier (D.obj i)) : a • x = (R.map (f i).op).hom a • x := rfl
  have hN (a : R.obj (op S)) (x : carrier N) : a • x = (ρ.app (op S)).hom a • x := rfl
  let G : Submodule (R.obj (op S)) ((∀ i, carrier (D.obj i)) × carrier N) :=
    { carrier := {x | IsInvariant D x.1 ∧
        ∀ i, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (x.1 i)) = oneTmul (f i) N x.2}
      zero_mem' := ⟨IsInvariant.zero D, fun i ↦ by simp⟩
      add_mem' {x y} hx hy := ⟨hx.1.add hy.1,
        fun i ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, hx.2, hy.2]⟩
      smul_mem' a x hx := ⟨hx.1.smul a, fun i ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hD, hN, (reduce ρ _).map_smulₛₗ,
          map_smul, hx.2 i, NatTrans.naturality_hom_apply_op, (oneTmul (f i) N).map_smulₛₗ]⟩ }
  let π : G →ₗ[R.obj (op S)] carrier N := LinearMap.snd _ _ _ ∘ₗ G.subtype
  have hπ : Function.Surjective π := fun n ↦ by
    obtain ⟨x, hx⟩ := hρ.exists_isInvariant e hf n
    exact ⟨⟨(x, n), hx⟩, rfl⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π (g.toLinearMapOfCompHom hN) hπ
  refine ⟨fun i ↦ (LinearMap.proj i ∘ₗ LinearMap.fst _ _ _ ∘ₗ G.subtype ∘ₗ h
    ).toSemilinearMapOfCompHom (hD i), fun m ↦ ?_⟩
  have h2 : (h m).val.2 = g m := by
    simpa only [π, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.snd_apply,
      LinearMap.coe_toLinearMapOfCompHom] using LinearMap.congr_fun hh m
  simp only [LinearMap.coe_toSemilinearMapOfCompHom, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.fst_apply, LinearMap.proj_apply]
  exact h2 ▸ (h m).property

/-- Semilinear maps `M → D i` with invariant values, whose linear extensions `(f i)^* M → D i` are
bijective, show that `M` descends `D`. -/
private theorem nonempty_iso_of_isInvariant {M : Fiber R S}
    (s : ∀ i, carrier M →ₛₗ[(R.map (f i).op).hom] carrier (D.obj i))
    (hs : ∀ m, IsInvariant D fun i ↦ s i m)
    (hb : ∀ i, Function.Bijective (linearMap (desc (s i)))) :
    Nonempty (((finiteProjectiveOver R).toDescentData f).obj M ≅ D) := by
  have (i : ι) : IsIso (desc (s i)) := isIso_of_bijective _ (hb i)
  refine ⟨objIsoMk (fun i ↦ asIso (desc (s i))) fun Y q i j u v hu hv ↦
    hom_ext_pullbackObj fun m ↦ ?_⟩
  rw [linearMap_comp_apply, linearMap_comp_apply, asIso_hom, asIso_hom, linearMap_map_oneTmul,
    linearMap_desc_oneTmul, isInvariant_iff.mp (hs m) q u v hu hv,
    linearMap_mapCompIso_inv_hom_oneTmul, linearMap_map_oneTmul, linearMap_desc_oneTmul]

/-- Let `s : M → D i` be a semilinear map whose reduction is an isomorphism, in the sense that it is
the composite of a semilinear map `g : M → N` inducing an isomorphism on reductions with the
restriction of `N` to `X i`. Then the linear extension `(f i)^* M → D i` is bijective. -/
private theorem _root_.TauCeti.IsPadicLift.bijective_linearMap_desc (hρ : IsPadicLift ρ p)
    {M : Fiber R S}
    {g : carrier M →ₛₗ[(ρ.app (op S)).hom] carrier N} [IsIso (reduceDesc ρ g)] {i : ι}
    {s : carrier M →ₛₗ[(R.map (f i).op).hom] carrier (D.obj i)}
    (hs : ∀ m, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (s m)) = oneTmul (f i) N (g m)) :
    Function.Bijective (linearMap (desc s)) := by
  let γ := pullbackMap (f i) (reduceDesc ρ g)
  have key (y) : linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (linearMap (desc s) y)) =
      linearMap γ (reduceMap ρ (f i) M y) :=
    comp_ext (linearMap (desc s)) ((linearMap (mapObjHom (mapRing ρ) e i)).comp (reduce ρ _))
      (reduceMap ρ (f i) M) (linearMap γ) rfl (fun m ↦ by
        rw [LinearMap.comp_apply, linearMap_desc_oneTmul, hs, reduceMap_oneTmul,
          linearMap_map_oneTmul, linearMap_reduceDesc_reduce]) y
  have hγ : IsIso γ := inferInstance
  have := hρ.isAdicComplete (X i)
  have hr := IsAdicComplete.le_jacobson (Ideal.span {(p : R.obj (op (X i)))})
  have hsurj : Function.Surjective (linearMap (desc s)) := by
    refine LinearMap.surjective_of_surjective_comp_mkQ _ _ hr fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, hx⟩ := reduceMap_surjective ρ (hρ.surjective (X i)) (f i) M
      (linearMap (inv γ) (linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ y)))
    refine ⟨x, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    rw [Submodule.mem_span_singleton_smul_top_iff]
    apply (exists_congr fun _ ↦ eq_comm).mp
    refine exists_eq_smul_of_reduce_eq_zero ρ (hρ.dvd (X i)) ?_
    refine linearMap_injective_of_isIso (mapObjHom (mapRing ρ) e i) ?_
    rw [map_sub, map_sub, key, hx, ← linearMap_comp_apply, IsIso.inv_hom_id, linearMap_id_apply,
      sub_self, map_zero]
  refine ⟨LinearMap.injective_of_surjective_of_ker_le_smul _ hr hsurj ?_, hsurj⟩
  intro y hy
  rw [LinearMap.mem_ker] at hy
  rw [Submodule.mem_span_singleton_smul_top_iff]
  apply (exists_congr fun _ ↦ eq_comm).mp
  refine exists_eq_smul_of_reduceMap_eq_zero ρ (hρ.dvd (X i)) (f i)
    (linearMap_injective_of_isIso γ ?_)
  rw [← key, hy, map_zero, map_zero, map_zero]

/-- **Effective descent along a `p`-adic lift.** Let `ρ : R ⟶ R'` be a `p`-adic lift such that
additive cocycles along `f` with values in `R'` are coboundaries. If the reduction of a descent
datum of finite projective modules over `R` along `f` is effective, then so is the descent datum. -/
theorem _root_.TauCeti.IsPadicLift.exists_nonempty_toDescentData_obj_iso (hρ : IsPadicLift ρ p)
    (hf : SplitsCocycles R' f)
    (e : ((finiteProjectiveOver R').toDescentData f).obj N ≅ ((mapRing ρ).mapDescentData f).obj D) :
    ∃ M, Nonempty (((finiteProjectiveOver R).toDescentData f).obj M ≅ D) := by
  obtain ⟨M, g, _⟩ := hρ.exists_isIso_reduceDesc N
  obtain ⟨s, hs⟩ := hρ.exists_isInvariant_family e hf g
  exact ⟨M, nonempty_iso_of_isInvariant s (fun m ↦ (hs m).1) fun i ↦
    hρ.bijective_linearMap_desc e fun m ↦ (hs m).2 i⟩

/-- **Descent of finite projective modules along a `p`-adic lift.** Let `ρ : R ⟶ R'` be a `p`-adic
lift of presheaves of commutative rings, and let `f` be a family of morphisms such that an ideal of
`R'(S)` which generates the unit ideal of every `R'(X i)` is the unit ideal. If descent of finite
projective modules over `R'` along `f` is effective, then the category of finite projective modules
over `R(S)` is equivalent to the category of descent data of finite projective modules over `R`
along `f`. -/
theorem _root_.TauCeti.IsPadicLift.isEquivalence_toDescentData (hρ : IsPadicLift ρ p)
    [((finiteProjectiveOver R').toDescentData f).IsEquivalence]
    (hI : ∀ I : Ideal (R'.obj (op S)), (∀ i, I.map (R'.map (f i).op).hom = ⊤) → I = ⊤) :
    ((finiteProjectiveOver R).toDescentData f).IsEquivalence := by
  have hR' := isSheafFor_of_full_of_faithful (R := R') (f := f)
  obtain ⟨h⟩ := (hρ.isSheafFor hR').nonempty_fullyFaithful_toDescentData
  have := h.full
  have := h.faithful
  refine { essSurj := ⟨fun D ↦ ?_⟩ }
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (finiteProjectiveOver R').toDescentData f) (((mapRing ρ).mapDescentData f).obj D)
  exact hρ.exists_nonempty_toDescentData_obj_iso
    ((isSheafFor_iff_injective_and_hasScalarGluing.mp hR').2.splitsCocycles hI) e

end TauCeti.finiteProjectiveOver
