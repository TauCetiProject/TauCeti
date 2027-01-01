/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Ladder
public import TauCeti.Algebra.Homology.Ext.Relative

/-!
# The Mayer–Vietoris sequence of an excisive square

Let `Φ : C ⥤ A` be a functor to an abelian category and

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

a commutative square of `C` such that `Φ i` and `Φ i'` are monomorphisms and the induced map
`coker (Φ i') ⟶ coker (Φ i)` is an isomorphism. Comparing the long exact sequences of the pairs
`i'` and `i` (`TauCeti.RelativeExt`) gives, for every object `F` of `A`, the long exact sequence

`⋯ ⟶ Extⁿ(Φ V, F) ⟶ Extⁿ(Φ V', F) × Extⁿ(Φ U, F) ⟶ Extⁿ(Φ U', F) ⟶ Extⁿ⁺¹(Φ V, F) ⟶ ⋯`.

For the free abelian sheaves on the objects of a site and a square exhibiting `V` as the union of
`V'` and `U` with intersection `U'`, it is the Mayer–Vietoris sequence of sheaf cohomology.

## Main declarations

* `TauCeti.RelativeExt.mayerVietorisδ`: the connecting map `Extⁿ(Φ U', F) ⟶ Extⁿ⁺¹(Φ V, F)`;
* `TauCeti.RelativeExt.exact_prod_precomp_sub`,
  `TauCeti.RelativeExt.exact_sub_mayerVietorisδ` and
  `TauCeti.RelativeExt.exact_mayerVietorisδ_prod_precomp`: exactness;
* `TauCeti.RelativeExt.mayerVietorisδ_comp` and `TauCeti.RelativeExt.precomp_mayerVietorisδ`:
  naturality of the connecting map in `F` and in the square.
-/

public section

open CategoryTheory Limits Abelian

universe w v v' u u'

namespace TauCeti.RelativeExt

noncomputable section

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A] [HasExt.{w} A]
  (Φ : C ⥤ A) (F : A) {G : A} {U' V' U V : C} {i' : U' ⟶ V'} {i : U ⟶ V} {a : U' ⟶ U}
  {b : V' ⟶ V} (w : i' ≫ b = a ≫ i) [Mono (Φ.map i')]
  [IsIso (relativeCokernelMap Φ i' i a b w)]

/-- The connecting map `Extⁿ(Φ U', F) ⟶ Extⁿ⁺¹(Φ V, F)` of the Mayer–Vietoris sequence of an
excisive square: the connecting map of the pair `i'`, followed by the identification of the relative
groups of `i'` and `i` and by the map `Extⁿ⁺¹(coker (Φ i), F) ⟶ Extⁿ⁺¹(Φ V, F)`. -/
def mayerVietorisδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) : Ext (Φ.obj U') F n₀ →+ Ext (Φ.obj V) F n₁ :=
  ((toExt Φ F i n₁).comp (mapAddEquiv Φ F i i' a b w n₁).symm.toAddMonoidHom).comp (δ Φ F i' h)

lemma mayerVietorisδ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : Ext (Φ.obj U') F n₀) :
    mayerVietorisδ Φ F w h x =
      toExt Φ F i n₁ ((mapAddEquiv Φ F i i' a b w n₁).symm (δ Φ F i' h x)) :=
  (rfl)

/-! ### Naturality -/

variable {F} in
/-- The Mayer–Vietoris connecting map commutes with composition with `Ext` classes in the second
argument. -/
lemma mayerVietorisδ_comp {n₀ n₁ p m₀ m₁ : ℕ} (h : 1 + n₀ = n₁) (x : Ext (Φ.obj U') F n₀)
    (β : Ext F G p) (h₀ : n₀ + p = m₀) (h₁ : n₁ + p = m₁) :
    mayerVietorisδ Φ G w (show 1 + m₀ = m₁ by lia) (x.comp β h₀) =
      (mayerVietorisδ Φ F w h x).comp β h₁ := by
  rw [mayerVietorisδ_apply, mayerVietorisδ_apply, ← toExt_comp, δ_comp Φ F i' h x β h₀ h₁]
  congr 1
  rw [AddEquiv.symm_apply_eq, mapAddEquiv_apply, map_comp, ← mapAddEquiv_apply,
    AddEquiv.apply_symm_apply]

/-- The Mayer–Vietoris connecting maps commute with the maps induced by a morphism of excisive
squares. -/
lemma precomp_mayerVietorisδ {U₁' V₁' U₁ V₁ : C} {i₁' : U₁' ⟶ V₁'} {i₁ : U₁ ⟶ V₁} {a₁ : U₁' ⟶ U₁}
    {b₁ : V₁' ⟶ V₁} (w₁ : i₁' ≫ b₁ = a₁ ≫ i₁) [Mono (Φ.map i₁')]
    [IsIso (relativeCokernelMap Φ i₁' i₁ a₁ b₁ w₁)] (p : U₁' ⟶ U') (q : V₁' ⟶ V') (r : U₁ ⟶ U)
    (s : V₁ ⟶ V) (hpq : i₁' ≫ q = p ≫ i') (hrs : i₁ ≫ s = r ≫ i) (hqs : b₁ ≫ s = q ≫ b)
    {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : Ext (Φ.obj U') F n₀) :
    (Ext.mk₀ (Φ.map s)).comp (mayerVietorisδ Φ F w h x) (zero_add n₁) =
      mayerVietorisδ Φ F w₁ h ((Ext.mk₀ (Φ.map p)).comp x (zero_add n₀)) := by
  rw [mayerVietorisδ_apply, mayerVietorisδ_apply, ← toExt_map Φ F i i₁ r s hrs,
    ← map_δ Φ F i' i₁' p q hpq]
  congr 1
  rw [AddEquiv.eq_symm_apply, mapAddEquiv_apply, map_map]
  obtain ⟨y, hy⟩ := (mapAddEquiv Φ F i i' a b w n₁).surjective (δ Φ F i' h x)
  rw [← hy, AddEquiv.symm_apply_apply, mapAddEquiv_apply, map_map, map_apply, map_apply]
  -- the map of cokernels induced by a square depends only on its component `V₁' ⟶ V`
  congr 2
  exact (cancel_epi (cokernel.π _)).1 (by
    rw [cokernel_π_relativeCokernelMap, cokernel_π_relativeCokernelMap, hqs])

/-! ### Exactness -/

variable [Mono (Φ.map i)]

/-- The connecting map of the pair `i`, read in the relative groups of `i'`, is restriction to `U'`
followed by the connecting map of `i'`. -/
private lemma δ_comp_precomp {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    (δ Φ F i' h).comp ((Ext.mk₀ (Φ.map a)).precomp F (zero_add n₀)) =
      (mapAddEquiv Φ F i i' a b w n₁).toAddMonoidHom.comp (δ Φ F i h) := by
  ext x
  simp only [AddMonoidHom.comp_apply, Ext.bilinearComp_apply_apply, AddEquiv.coe_toAddMonoidHom]
  rw [mapAddEquiv_apply, map_δ]

omit [Mono (Φ.map i')] [Mono (Φ.map i)] in
/-- Restricting to `V'` a class with supports, read in the relative groups of `i'`, is forgetting
the supports for `i'`. -/
private lemma precomp_comp_toExt (n : ℕ) :
    ((Ext.mk₀ (Φ.map b)).precomp F (zero_add n)).comp
      ((toExt Φ F i n).comp (mapAddEquiv Φ F i i' a b w n).symm.toAddMonoidHom) =
        toExt Φ F i' n := by
  ext x
  simp only [AddMonoidHom.comp_apply, Ext.bilinearComp_apply_apply, AddEquiv.coe_toAddMonoidHom]
  rw [← toExt_map Φ F i i' a b w, ← mapAddEquiv_apply, AddEquiv.apply_symm_apply]

include w in
/-- The Mayer–Vietoris sequence is exact at `Extⁿ(Φ V', F) × Extⁿ(Φ U, F)`. -/
theorem exact_prod_precomp_sub (n : ℕ) :
    Function.Exact
      (((Ext.mk₀ (Φ.map b)).precomp F (zero_add n)).prod
        ((Ext.mk₀ (Φ.map i)).precomp F (zero_add n)))
      (((Ext.mk₀ (Φ.map i')).precomp F (zero_add n)).comp
          (AddMonoidHom.fst (Ext (Φ.obj V') F n) (Ext (Φ.obj U) F n)) -
        ((Ext.mk₀ (Φ.map a)).precomp F (zero_add n)).comp
          (AddMonoidHom.snd (Ext (Φ.obj V') F n) (Ext (Φ.obj U) F n))) := by
  let e := mapAddEquiv Φ F i i' a b w
  refine Function.Exact.prod_sub
    (i := (toExt Φ F i n).comp (e n).symm.toAddMonoidHom)
    (d := (e (1 + n)).toAddMonoidHom.comp (δ Φ F i rfl))
    ((exact_precomp_δ Φ F i rfl).comp_injective _ (e (1 + n)).injective (e (1 + n)).map_zero)
    (exact_toExt_precomp Φ F i' n) ?_ ?_ (precomp_comp_toExt Φ F w n) ?_ (δ_comp_precomp Φ F w rfl)
  · exact AddMonoidHom.ext fun x ↦ (exact_toExt_precomp Φ F i n).apply_apply_eq_zero _
  · exact AddMonoidHom.ext (exact_precomp_δ Φ F i' rfl).apply_apply_eq_zero
  · ext x
    simp [← Functor.map_comp, w]

/-- The Mayer–Vietoris sequence is exact at `Extⁿ(Φ U', F)`. -/
theorem exact_sub_mayerVietorisδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact
      (((Ext.mk₀ (Φ.map i')).precomp F (zero_add n₀)).comp
          (AddMonoidHom.fst (Ext (Φ.obj V') F n₀) (Ext (Φ.obj U) F n₀)) -
        ((Ext.mk₀ (Φ.map a)).precomp F (zero_add n₀)).comp
          (AddMonoidHom.snd (Ext (Φ.obj V') F n₀) (Ext (Φ.obj U) F n₀)))
      (mayerVietorisδ Φ F w h) := by
  rw [mayerVietorisδ]
  exact Function.Exact.sub_comp (exact_precomp_δ Φ F i' h)
    (Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _)
      (mapAddEquiv Φ F i i' a b w n₁).symm (AddEquiv.refl _)
      (AddMonoidHom.ext fun _ ↦ ((mapAddEquiv Φ F i i' a b w n₁).symm_apply_apply _).symm)
      (AddMonoidHom.ext fun _ ↦ rfl) (exact_δ_toExt Φ F i h))
    (δ_comp_precomp Φ F w h)

/-- The Mayer–Vietoris sequence is exact at `Extⁿ⁺¹(Φ V, F)`. -/
theorem exact_mayerVietorisδ_prod_precomp {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (mayerVietorisδ Φ F w h)
      (((Ext.mk₀ (Φ.map b)).precomp F (zero_add n₁)).prod
        ((Ext.mk₀ (Φ.map i)).precomp F (zero_add n₁))) := by
  rw [mayerVietorisδ]
  exact Function.Exact.addMonoidHom_comp_prod (exact_δ_toExt Φ F i' h)
    (Function.Exact.of_ladder_addEquiv_of_exact' (mapAddEquiv Φ F i i' a b w n₁).symm
      (AddEquiv.refl _) (AddEquiv.refl _) (AddMonoidHom.ext fun _ ↦ rfl)
      (AddMonoidHom.ext fun _ ↦ rfl) (exact_toExt_precomp Φ F i n₁))
    (precomp_comp_toExt Φ F w n₁)

end

end TauCeti.RelativeExt
