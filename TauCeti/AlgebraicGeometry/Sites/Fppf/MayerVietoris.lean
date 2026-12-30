/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Relative.MayerVietoris
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections

/-!
# The Mayer–Vietoris sequence of fppf cohomology

Let `T` be an `S`-scheme covered by two open immersions `g₁ : T₁ ⟶ T` and `g₂ : T₂ ⟶ T` of
`S`-schemes, with intersection `T₁₂ = T₁ ×_T T₂`. For an abelian sheaf `F` on the big fppf site of
`S`, this file proves the Mayer–Vietoris long exact sequence

`⋯ ⟶ Hⁿ(T, F) ⟶ Hⁿ(T₁, F) × Hⁿ(T₂, F) ⟶ Hⁿ(T₁₂, F) ⟶ Hⁿ⁺¹(T, F) ⟶ ⋯`

whose maps are `x ↦ (x|_{T₁}, x|_{T₂})` and `(x, y) ↦ x|_{T₁₂} - y|_{T₁₂}`. For two opens `V₁` and
`V₂` covering `T`, the square is `AlgebraicGeometry.Scheme.isPullback_overOpensι`.

The sequence comes from excision: the pairs `(T₁, T₁₂)` and `(T, T₂)` have the same relative
cohomology (`isIso_relativeCokernelMap_of_opensRange_sup_eq_top`).

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_relativeCokernelMap_of_opensRange_sup_eq_top`: the excision
  isomorphism of relative free sheaves for a cover by two open immersions;
* `AlgebraicGeometry.Scheme.fppfCohomology.mayerVietorisδ`: the connecting map
  `Hⁿ(T₁₂, F) ⟶ Hⁿ⁺¹(T, F)`;
* `AlgebraicGeometry.Scheme.fppfCohomology.exact_restrict_prod_restrict`,
  `AlgebraicGeometry.Scheme.fppfCohomology.exact_restrict_sub_restrict` and
  `AlgebraicGeometry.Scheme.fppfCohomology.exact_mayerVietorisδ`: exactness at the three terms;
* `AlgebraicGeometry.Scheme.fppfCohomology.map_mayerVietorisδ` and
  `AlgebraicGeometry.Scheme.fppfCohomology.restrict_mayerVietorisδ`: naturality of the connecting
  map in the sheaf and in the square;
* `AlgebraicGeometry.Scheme.fppfCohomology.subsingleton_of_isPullback`: if the cohomology of `T₁₂`
  vanishes in degree `n` and those of `T₁` and `T₂` in degree `n + 1`, then that of `T` vanishes in
  degree `n + 1`.
-/

public section

universe u

open CategoryTheory Limits Opposite Abelian TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- **Excision for a cover by two open immersions.** Consider a commutative square of `S`-schemes

```text
U' --i'--> V'
|a         |b
U  --i-->  V
```

in which `i` and `b` are open immersions covering `V`, and every pair of morphisms to `U` and `V'`
that agree in `V` factors through `U'`. Then the map `ℤ_{V'} / ℤ_{U'} ⟶ ℤ_V / ℤ_U` of quotients of
free abelian fppf sheaves is an isomorphism. -/
theorem isIso_relativeCokernelMap_of_opensRange_sup_eq_top {U' V' U V : Over S} {i' : U' ⟶ V'}
    {i : U ⟶ V} {a : U' ⟶ U} {b : V' ⟶ V} (w : i' ≫ b = a ≫ i) [IsOpenImmersion i.left]
    [IsOpenImmersion b.left] (hV : i.left.opensRange ⊔ b.left.opensRange = ⊤)
    (h : ∀ ⦃Y : Over S⦄ (k₁ : Y ⟶ U) (k₂ : Y ⟶ V'), k₁ ≫ i = k₂ ≫ b → ∃ c : Y ⟶ U', c ≫ i' = k₂) :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      i' i a b w) := by
  refine ((uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun G s hs ↦ ?_
  have hG : Presieve.IsSheaf (fppfTopology.over S) (G.obj ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj _).1 G.property)
  obtain ⟨t, ht, huniq⟩ := existsUnique_map_eq_of_opensRange_sup_eq_top
    zariskiTopology_le_fppfTopology hG i b hV (0 : G.obj.obj _) s fun Y k₁ k₂ hk ↦ by
      obtain ⟨c, rfl⟩ := h k₁ k₂ hk
      simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, map_zero, op_comp,
        Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
        (AddMonoidHom.mem_ker).1 hs]
  simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at ht huniq
  exact ⟨t, ⟨(AddMonoidHom.mem_ker).2 ht.1, ht.2⟩,
    fun t' ht' ↦ huniq t' ⟨(AddMonoidHom.mem_ker).1 ht'.1, ht'.2⟩⟩

namespace fppfCohomology

noncomputable section

variable {F G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} {T₁₂ T₁ T₂ T : Over S}
  {p₁ : T₁₂ ⟶ T₁} {p₂ : T₁₂ ⟶ T₂} {g₁ : T₁ ⟶ T} {g₂ : T₂ ⟶ T} (sq : IsPullback p₁ p₂ g₁ g₂)
  [IsOpenImmersion g₁.left] [IsOpenImmersion g₂.left]
  (hT : g₁.left.opensRange ⊔ g₂.left.opensRange = ⊤)

include sq hT in
/-- The pairs `(T₁, T₁₂)` and `(T, T₂)` have the same relative free sheaf. -/
private lemma isIso_relativeCokernelMap_of_isPullback :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      p₁ g₂ p₂ g₁ sq.w) :=
  isIso_relativeCokernelMap_of_opensRange_sup_eq_top sq.w (sup_comm _ _ |>.trans hT)
    fun _ k₁ k₂ hk ↦ ⟨sq.lift k₂ k₁ hk.symm, sq.lift_fst _ _ _⟩

omit [IsOpenImmersion g₁.left] in
include sq in
/-- The projection of the intersection to `T₁` is a monomorphism. -/
private lemma mono_fst_of_isPullback : Mono p₁ :=
  sq.mono_fst_of_mono (Over.mono_of_mono_left g₂)

variable (F) in
/-- The connecting map `Hⁿ(T₁₂, F) ⟶ Hⁿ⁺¹(T, F)` of the Mayer–Vietoris sequence of a cover of `T` by
two open immersions with intersection `T₁₂`. -/
def mayerVietorisδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    fppfCohomology F T₁₂ n₀ →+ fppfCohomology F T n₁ :=
  haveI := isIso_relativeCokernelMap_of_isPullback sq hT
  haveI := mono_fst_of_isPullback sq
  RelativeExt.mayerVietorisδ (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)) F sq.w h

/-- The Mayer–Vietoris connecting map commutes with change of coefficients. -/
lemma map_mayerVietorisδ (φ : F ⟶ G) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : fppfCohomology F T₁₂ n₀) :
    map φ T n₁ (mayerVietorisδ F sq hT h x) = mayerVietorisδ G sq hT h (map φ T₁₂ n₀ x) := by
  have := isIso_relativeCokernelMap_of_isPullback sq hT
  have := mono_fst_of_isPullback sq
  rw [map_apply, map_apply, mayerVietorisδ, mayerVietorisδ,
    RelativeExt.mayerVietorisδ_comp _ _ h x _ (add_zero n₀) (add_zero n₁)]

/-- The Mayer–Vietoris connecting maps commute with restriction along a morphism of squares. -/
lemma restrict_mayerVietorisδ {T₁₂' T₁' T₂' T' : Over S} {p₁' : T₁₂' ⟶ T₁'} {p₂' : T₁₂' ⟶ T₂'}
    {g₁' : T₁' ⟶ T'} {g₂' : T₂' ⟶ T'} (sq' : IsPullback p₁' p₂' g₁' g₂') [IsOpenImmersion g₁'.left]
    [IsOpenImmersion g₂'.left] (hT' : g₁'.left.opensRange ⊔ g₂'.left.opensRange = ⊤)
    (f₁₂ : T₁₂' ⟶ T₁₂) (f₁ : T₁' ⟶ T₁) (f₂ : T₂' ⟶ T₂) (f : T' ⟶ T) (h₁ : p₁' ≫ f₁ = f₁₂ ≫ p₁)
    (h₂ : p₂' ≫ f₂ = f₁₂ ≫ p₂) (hf₁ : g₁' ≫ f = f₁ ≫ g₁) (hf₂ : g₂' ≫ f = f₂ ≫ g₂) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) (x : fppfCohomology F T₁₂ n₀) :
    restrict F f n₁ (mayerVietorisδ F sq hT h x) =
      mayerVietorisδ F sq' hT' h (restrict F f₁₂ n₀ x) := by
  have := isIso_relativeCokernelMap_of_isPullback sq hT
  have := isIso_relativeCokernelMap_of_isPullback sq' hT'
  have := mono_fst_of_isPullback sq
  have := mono_fst_of_isPullback sq'
  rw [restrict_apply, restrict_apply, mayerVietorisδ, mayerVietorisδ]
  exact RelativeExt.precomp_mayerVietorisδ _ F sq.w sq'.w f₁₂ f₁ f₂ f h₁ hf₂ h₂ hf₁ h x

include hT in
/-- The Mayer–Vietoris sequence starts with an injection
`H⁰(T, F) ⟶ H⁰(T₁, F) × H⁰(T₂, F)`. -/
theorem restrict_prod_restrict_injective :
    Function.Injective ((restrict F g₁ 0).prod (restrict F g₂ 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ (zeroEquiv F T).injective ?_
  have hF : Presieve.IsSheaf (fppfTopology.over S) (F.obj ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ F.obj _).1 F.property)
  have hx' : restrict F g₁ 0 x = 0 ∧ restrict F g₂ 0 x = 0 := Prod.ext_iff.1 hx
  have h₁ : F.obj.map g₁.op (zeroEquiv F T x) = 0 := by
    rw [← zeroEquiv_restrict, hx'.1, map_zero]
  have h₂ : F.obj.map g₂.op (zeroEquiv F T x) = 0 := by
    rw [← zeroEquiv_restrict, hx'.2, map_zero]
  have := (existsUnique_map_eq_of_opensRange_sup_eq_top zariskiTopology_le_fppfTopology hF g₁ g₂ hT
    (0 : F.obj.obj _) (0 : F.obj.obj _) fun Y k₁ k₂ _ ↦ by simp)
  rw [map_zero]
  exact this.unique ⟨h₁, h₂⟩ (by simp)

include sq hT

variable (F) in
/-- The Mayer–Vietoris sequence is exact at `Hⁿ(T₁, F) × Hⁿ(T₂, F)`: classes on `T₁` and `T₂` come
from a class on `T` exactly when they agree on the intersection. -/
theorem exact_restrict_prod_restrict (n : ℕ) :
    Function.Exact ((restrict F g₁ n).prod (restrict F g₂ n))
      ((restrict F p₁ n).comp
        (AddMonoidHom.fst (fppfCohomology F T₁ n) (fppfCohomology F T₂ n)) -
        (restrict F p₂ n).comp
        (AddMonoidHom.snd (fppfCohomology F T₁ n) (fppfCohomology F T₂ n))) := by
  have := isIso_relativeCokernelMap_of_isPullback sq hT
  have := mono_fst_of_isPullback sq
  have : Mono g₂ := Over.mono_of_mono_left g₂
  simp only [restrict_eq_precomp]
  exact RelativeExt.exact_prod_precomp_sub _ F sq.w n

variable (F) in
/-- The Mayer–Vietoris sequence is exact at `Hⁿ(T₁₂, F)`. -/
theorem exact_restrict_sub_restrict {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact ((restrict F p₁ n₀).comp
        (AddMonoidHom.fst (fppfCohomology F T₁ n₀) (fppfCohomology F T₂ n₀)) -
      (restrict F p₂ n₀).comp
        (AddMonoidHom.snd (fppfCohomology F T₁ n₀) (fppfCohomology F T₂ n₀)))
      (mayerVietorisδ F sq hT h) := by
  have := isIso_relativeCokernelMap_of_isPullback sq hT
  have := mono_fst_of_isPullback sq
  have : Mono g₂ := Over.mono_of_mono_left g₂
  simp only [restrict_eq_precomp]
  exact RelativeExt.exact_sub_mayerVietorisδ _ F sq.w h

variable (F) in
/-- The Mayer–Vietoris sequence is exact at `Hⁿ⁺¹(T, F)`. -/
theorem exact_mayerVietorisδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (mayerVietorisδ F sq hT h) ((restrict F g₁ n₁).prod (restrict F g₂ n₁)) := by
  have := isIso_relativeCokernelMap_of_isPullback sq hT
  have := mono_fst_of_isPullback sq
  have : Mono g₂ := Over.mono_of_mono_left g₂
  simp only [restrict_eq_precomp]
  exact RelativeExt.exact_mayerVietorisδ_prod_precomp _ F sq.w h

/-- If the cohomology of the intersection `T₁₂` vanishes in degree `n` and the cohomology of `T₁`
and of `T₂` vanishes in degree `n + 1`, then the cohomology of `T` vanishes in degree `n + 1`. -/
theorem subsingleton_of_isPullback {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    [Subsingleton (fppfCohomology F T₁₂ n₀)] [Subsingleton (fppfCohomology F T₁ n₁)]
    [Subsingleton (fppfCohomology F T₂ n₁)] : Subsingleton (fppfCohomology F T n₁) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (exact_mayerVietorisδ F sq hT h x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

end

end fppfCohomology

end AlgebraicGeometry.Scheme
