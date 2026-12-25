/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-!
# Tensoring sections of `𝒪_X`-modules with a section

Let `F` be an `𝒪_X`-module and `L` an `𝒪_X`-module with a section `e` over an open `U`. Tensoring
with `e` is the `Γ(X, U)`-linear map `Γ(F, U) → Γ(F ⊗ L, U)`, `t ↦ t ⊗ e`
(`Scheme.Modules.tmulRight`), and the tensor powers `eⁿ ∈ Γ(Lⁿ, U)` of `e`
(`Scheme.Modules.tensorPowSection`, with `Lⁿ = TauCeti.tensorPow L n`) give the maps
`t ↦ t ⊗ eⁿ` into `Γ(F ⊗ Lⁿ, U)`. If `e` is a basis of `L` over `U`, that is, on every open
`W ≤ U` every section of `L` is a unique regular multiple of the restriction of `e`, then these
maps are bijective: over `U`, tensoring with `L` does not change the sections.

These maps describe the sections of twists of a module by powers of a line bundle; see
`TauCeti/AlgebraicGeometry/LineBundle/Twisted/Sections.lean` for their use over the nonvanishing
locus of a section of an invertible sheaf.

The monoidal tensor product `F ⊗ N` is the sheafification of the sectionwise tensor product, and
`t ⊗ e` is the image of the pure tensor under the sheafification unit. Its stalk at `x` is the
tensor product `F_x ⊗ N_x` over `𝒪_{X,x}` under `TauCeti.SheafOfModules.tensorStalkEquivMonoidal`.
The germ of `s ⊗ t` corresponds to `s_x ⊗ t_x`, which computes nonvanishing loci of tensor products
of sections.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tmulRight`: the linear map `t ↦ t ⊗ e` on sections.
* `AlgebraicGeometry.Scheme.Modules.tensorWithSection`: tensoring by a global section.
* `AlgebraicGeometry.Scheme.Modules.tensorPowSection`: the tensor powers `eⁿ ∈ Γ(Lⁿ, U)`.
* `AlgebraicGeometry.Scheme.Modules.tensorPowProdSection`, bundled as the multilinear map
  `AlgebraicGeometry.Scheme.Modules.tensorPowProdMultilinear`: the product
  `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections, a section of `Lᵐ`.
* `AlgebraicGeometry.Scheme.Modules.mulTensorPowSections`: the product `Γ(Lᵐ, U) × Γ(Lⁿ, U) →
  Γ(Lⁿ⁺ᵐ, U)` of sections of tensor powers, through the block decomposition `Lᵐ ⊗ Lⁿ ≅ Lⁿ⁺ᵐ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.surjective_sectionsFunctor_μ_iff_of_iso`: whether products of
  sections generate the sections of a tensor product depends only on the isomorphism classes of
  the factors.
* `AlgebraicGeometry.Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight` and
  `AlgebraicGeometry.Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight`: under the
  comparison with the sheafification of the sectionwise tensor product, `t ⊗ e` is the image of
  the pure tensor under the sheafification unit.
* `AlgebraicGeometry.Scheme.Modules.tensorStalkEquiv_germ_tmulRight`: the germ of `s ⊗ t`
  corresponds to `s_x ⊗ t_x`.
* `AlgebraicGeometry.Scheme.Modules.stalk_tensor_induction`: the germs of pure tensors of sections
  over a basis of opens generate the stalks of `M ⊗ N`.
* `AlgebraicGeometry.Scheme.Modules.bijective_tmulRight` and
  `AlgebraicGeometry.Scheme.Modules.bijective_tmulRight_tensorPowSection`: `t ↦ t ⊗ eⁿ` is bijective
  when `e` is a basis of `L` over `U`.
* `AlgebraicGeometry.Scheme.Modules.bijective_smul_tensorPowSection`: if `e` is a basis of `L`
  over `U`, then `eⁿ` is a basis of `Lⁿ` over `U`.
* `AlgebraicGeometry.Scheme.Modules.tmulRight_tensorPowSection_add`: tensoring `t ⊗ eᵐ` with `eⁿ`
  gives `t ⊗ eⁿ⁺ᵐ` under the associator and the block decomposition `Lᵐ ⊗ Lⁿ ≅ Lⁿ⁺ᵐ`.
* `AlgebraicGeometry.Scheme.Modules.mulTensorPowSections_smul_tensorPowSection`: in a frame `e`,
  the product of `a eᵐ` and `b eⁿ` is `(a b) eⁿ⁺ᵐ`; products commute with restriction
  (`AlgebraicGeometry.Scheme.Modules.map_mulTensorPowSections`).

## References

* `AlgebraicGeometry.Scheme.Modules.surjective_sectionsFunctor_μ_iff_of_iso` is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Modules/TensorProduct.lean`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) {L : X.Modules}

/-! ### Tensoring sections with a section of `L` -/

/-- Tensoring with a section `e` of `L` over `U`: the `Γ(X, U)`-linear map
`Γ(F, U) → Γ(F ⊗ L, U)`, `t ↦ t ⊗ e`, through the tensor map of sections
`Γ(F, U) ⊗ Γ(L, U) → Γ(F ⊗ L, U)` of `Scheme.Modules.sectionsFunctor`. -/
def tmulRight {U : X.Opens} (e : Γ(L, U)) : Γ(F, U) →ₗ[Γ(X, U)] Γ(F ⊗ L, U) :=
  (Functor.LaxMonoidal.μ (sectionsFunctor U) F L).hom ∘ₗ
    (TensorProduct.mk Γ(X, U) Γ(F, U) Γ(L, U)).flip e

/-- `tmulRight F e t` is the image of `t ⊗ e` under the tensor map of sections. -/
theorem tmulRight_apply {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    tmulRight F e t = Functor.LaxMonoidal.μ (sectionsFunctor U) F L (t ⊗ₜ e) :=
  (rfl)

/-- Whether products of sections over `U` generate the sections of a tensor product depends only on
the isomorphism classes of the factors: the tensor map `Γ(M, U) ⊗ Γ(N, U) → Γ(M ⊗ N, U)` is
surjective exactly when `Γ(M', U) ⊗ Γ(N', U) → Γ(M' ⊗ N', U)` is, for `M ≅ M'` and `N ≅ N'`. -/
theorem surjective_sectionsFunctor_μ_iff_of_iso {U : X.Opens} {M N M' N' : X.Modules}
    (a : M ≅ M') (b : N ≅ N') :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) M N) ↔
      Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) M' N') := by
  let S := sectionsFunctor U
  -- Naturality of the tensor map conjugates one tensor map into the other by isomorphisms.
  have h : Functor.LaxMonoidal.μ S M' N' ∘ (S.map a.hom ⊗ₘ S.map b.hom) =
      S.map (a.hom ⊗ₘ b.hom) ∘ Functor.LaxMonoidal.μ S M N := by
    rw [← ConcreteCategory.coe_comp, ← ConcreteCategory.coe_comp,
      Functor.LaxMonoidal.μ_natural]
  rw [← Function.Surjective.of_comp_iff'
      (ConcreteCategory.bijective_of_isIso (S.map (a.hom ⊗ₘ b.hom))), ← h,
    Function.Surjective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (S.map a.hom ⊗ₘ S.map b.hom)).surjective]

/-- Under the identification of the monoidal tensor product with the sheafification of the
sectionwise tensor product, `s ⊗ t` is the image of the pure tensor under sheafification. -/
theorem tensorUnderlyingIso_hom_app_tmulRight {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    Hom.app (X := X) (F.tensorUnderlyingIso L).hom U (tmulRight F e t) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (F.val ⊗ L.val)).app (op U) (t ⊗ₜ e)) := by
  rw [tmulRight_apply]
  have h := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf F L
  have hu := TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app
    X.sheaf (F.val ⊗ L.val)
  exact congrArg (fun φ ↦ (φ.app (op U)).hom (t ⊗ₜ e)) (h.trans hu)

/-- A morphism from the sheafification of the sectionwise tensor product evaluates a tensor
of sections by first applying the sheafification unit. -/
theorem tensorUnderlyingIso_hom_comp_app_tmulRight {P : X.Modules}
    (p : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (F.val ⊗ L.val) ⟶ P)
    {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    Hom.app (X := X) ((F.tensorUnderlyingIso L).hom ≫ p) U
        (tmulRight F e t) =
      Hom.app (X := X) p U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (F.val ⊗ L.val)).app (op U) (t ⊗ₜ e)) := by
  -- `tensorUnderlyingIso` lives in sheaves of modules over `SheafOfModules.ringCatSheaf X.sheaf`,
  -- so the composite is formed in that category rather than in `X.Modules` (over
  -- `X.ringCatSheaf`). The two agree only up to unfolding, so the pattern of `Hom.comp_app` is not
  -- found syntactically; instantiating its morphisms elaborates it at the composite in the goal.
  rw [Hom.comp_app (φ := (F.tensorUnderlyingIso L).hom) (ψ := p), ConcreteCategory.comp_apply,
    tensorUnderlyingIso_hom_app_tmulRight]

/-- The germ of a tensor of sections of the monoidal product is the tensor of their germs. -/
@[simp]
theorem tensorStalkEquiv_germ_tmulRight {N : X.Modules} {U : X.Opens}
    (s : Γ(F, U)) (t : Γ(N, U)) {x : X} (hx : x ∈ U) :
    TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf F N x
        ((F ⊗ N).presheaf.germ U x hx (tmulRight F t s)) =
      F.presheaf.germ U x hx s ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx t := by
  rw [tmulRight_apply]
  exact TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ X.sheaf F N x U hx s t

/-- **Induction on the stalk of a tensor product.** The stalk of `M ⊗ N` at `x` is generated under
addition by the germs of the pure tensors `m ⊗ n` of sections over the members of a basis of opens
that contain `x` and lie in a given neighbourhood `V` of `x`. -/
@[elab_as_elim]
theorem stalk_tensor_induction {M N : X.Modules} {ι : Type*} {B : ι → X.Opens}
    (hB : Opens.IsBasis (Set.range B)) {x : X} {V : X.Opens} (hxV : x ∈ V)
    {motive : (M ⊗ N).presheaf.stalk x → Prop}
    (tmul : ∀ (i : ι) (hx : x ∈ B i), B i ≤ V → ∀ (m : Γ(M, B i)) (n : Γ(N, B i)),
      motive ((M ⊗ N).presheaf.germ (B i) x hx (tmulRight M n m)))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (z : (M ⊗ N).presheaf.stalk x) : motive z := by
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x
  obtain ⟨w, rfl⟩ := e.symm.surjective z
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U₁, hx₁, m, rfl⟩ := M.presheaf.exists_germ_eq a
    obtain ⟨U₂, hx₂, n, rfl⟩ := N.presheaf.exists_germ_eq b
    obtain ⟨_, ⟨i, rfl⟩, hx, hle⟩ := Opens.isBasis_iff_nbhd.mp hB
      (show x ∈ V ⊓ (U₁ ⊓ U₂) from ⟨hxV, hx₁, hx₂⟩)
    obtain ⟨hV, h₁, h₂⟩ : B i ≤ V ∧ B i ≤ U₁ ∧ B i ≤ U₂ := by simpa only [le_inf_iff] using hle
    have h := tmul i hx hV (M.presheaf.map (homOfLE h₁).op m) (N.presheaf.map (homOfLE h₂).op n)
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE h₁) x hx m,
      ← TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE h₂) x hx n]
    rw [tmulRight_apply] at h
    exact (congrArg motive (TauCeti.SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ
      X.sheaf M N x (B i) hx _ _)).mpr h
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- Tensoring with `e` is linear in `e`. -/
@[simp]
theorem tmulRight_smul {U : X.Opens} (r : Γ(X, U)) (e : Γ(L, U)) (t : Γ(F, U)) :
    tmulRight F (r • e) t = r • tmulRight F e t := by
  rw [tmulRight, LinearMap.map_smul]
  exact (Functor.LaxMonoidal.μ (sectionsFunctor U) F L).hom.map_smul r _

/-- Tensoring with `e` is additive in `e`. -/
theorem tmulRight_add {U : X.Opens} (e₁ e₂ : Γ(L, U)) (t : Γ(F, U)) :
    tmulRight F (e₁ + e₂) t = tmulRight F e₁ t + tmulRight F e₂ t := by
  rw [tmulRight_apply, tmulRight_apply, tmulRight_apply]
  exact (congrArg _ (TensorProduct.tmul_add t e₁ e₂)).trans (map_add _ _ _)

/-- Tensoring with the zero section gives zero. -/
@[simp]
theorem tmulRight_zero {U : X.Opens} (t : Γ(F, U)) :
    tmulRight F (0 : Γ(L, U)) t = 0 := by
  rw [tmulRight_apply]
  exact (congrArg _ (TensorProduct.tmul_zero _ t)).trans (map_zero _)

/-- Tensoring with `e` commutes with restriction. -/
theorem map_tmulRight {U W : X.Opens} (i : W ⟶ U) (e : Γ(L, U)) (t : Γ(F, U)) :
    (F ⊗ L).presheaf.map i.op (tmulRight F e t) =
      tmulRight F (L.presheaf.map i.op e) (F.presheaf.map i.op t) := by
  let G : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf := SheafOfModules.forget _
  let _ : G.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  -- The tensor map of sections is the component of the tensor map of the underlying presheaves,
  -- and restriction in the presheaf tensor product acts factorwise on pure tensors.
  exact (PresheafOfModulesOfCommRing.naturality_apply (Functor.LaxMonoidal.μ G F L) i.op
    (t ⊗ₜ e)).symm

/-- A morphism `g : L ⟶ L'` acts on `t ⊗ e` through `e`: `(F ◁ g) (t ⊗ e) = t ⊗ g e`. -/
theorem whiskerLeft_app_tmulRight {L' : X.Modules} (g : L ⟶ L') {U : X.Opens} (e : Γ(L, U))
    (t : Γ(F, U)) : (F ◁ g).app U (tmulRight F e t) = tmulRight F (g.app U e) t := by
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_right (sectionsFunctor U) F g)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- The associator and whiskerings of `ModuleCat` act on pure tensors as expected, and the
  -- sections functor applies `Hom.app`, so `h` is the claim with `tmulRight` unfolded.
  exact h.symm

/-- A morphism `g : F ⟶ F'` acts on `t ⊗ e` through `t`: `(g ▷ L) (t ⊗ e) = g t ⊗ e`. -/
theorem whiskerRight_app_tmulRight {F' : X.Modules} (g : F ⟶ F') {U : X.Opens} (e : Γ(L, U))
    (t : Γ(F, U)) : (g ▷ L).app U (tmulRight F e t) = tmulRight F' e (g.app U t) := by
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) g L)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- As in `whiskerLeft_app_tmulRight`, `h` is the claim with `tmulRight` unfolded.
  exact h.symm

/-- Morphisms `a : F ⟶ F'` and `b : L ⟶ L'` act on `t ⊗ e` factorwise:
`(a ⊗ₘ b) (t ⊗ e) = a t ⊗ b e`. -/
@[simp]
theorem tensorHom_app_tmulRight {F' L' : X.Modules} (a : F ⟶ F') (b : L ⟶ L') {U : X.Opens}
    (e : Γ(L, U)) (t : Γ(F, U)) :
    (a ⊗ₘ b).app U (tmulRight F e t) = tmulRight F' (b.app U e) (a.app U t) := by
  rw [MonoidalCategory.tensorHom_def, Hom.comp_app, ConcreteCategory.comp_apply,
    whiskerRight_app_tmulRight, whiskerLeft_app_tmulRight]

/-- The right unitor `F ⊗ 𝒪_X ≅ F` sends `t ⊗ r` to `r • t`. -/
theorem rightUnitor_hom_app_tmulRight {U : X.Opens} (r : Γ(X, U)) (t : Γ(F, U)) :
    (ρ_ F).hom.app U (tmulRight F (L := 𝟙_ X.Modules) r t) = r • t := by
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ r))
    (Functor.LaxMonoidal.right_unitality (sectionsFunctor U) F)
  simp only [sectionsFunctor_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- The left unitor of `ModuleCat` is `TensorProduct.lid`, so `h` reads `r • e` on the right, and
  -- the sections functor applies `Hom.app`.
  exact h.symm

/-- The inverse right unitor `F ≅ F ⊗ 𝒪_X` sends `t` to `t ⊗ 1`. -/
theorem rightUnitor_inv_app_eq_tmulRight {U : X.Opens} (t : Γ(F, U)) :
    (ρ_ F).inv.app U t = tmulRight F (L := 𝟙_ X.Modules) (1 : Γ(X, U)) t := by
  have h := rightUnitor_hom_app_tmulRight F (1 : Γ(X, U)) t
  rw [one_smul] at h
  conv_lhs => rw [← h]
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
  -- The identity of `Γ(F, U)` in `AddCommGrpCat` acts as the identity function.
  rfl

/-- The left unitor `𝒪_X ⊗ L ≅ L` sends `r ⊗ e` to `r • e`. -/
@[simp]
theorem leftUnitor_hom_app_tmulRight {U : X.Opens} (r : Γ(X, U)) (e : Γ(L, U)) :
    (λ_ L).hom.app U (tmulRight (𝟙_ X.Modules) e r) = r • e := by
  have h := congrArg (fun φ ↦ φ.hom (r ⊗ₜ e))
    (Functor.LaxMonoidal.left_unitality (sectionsFunctor U) L)
  simp only [sectionsFunctor_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- The left unitor of `ModuleCat` is `TensorProduct.lid`, so `h` reads `r • e` on the right, and
  -- the sections functor applies `Hom.app`.
  exact h.symm

/-- The associator `(F ⊗ L) ⊗ G ≅ F ⊗ (L ⊗ G)` sends `(t ⊗ e) ⊗ e'` to `t ⊗ (e ⊗ e')`. -/
@[simp]
theorem associator_hom_app_tmulRight {G : X.Modules} {U : X.Opens} (e' : Γ(G, U))
    (e : Γ(L, U)) (t : Γ(F, U)) :
    (α_ F L G).hom.app U (tmulRight (F ⊗ L) e' (tmulRight F e t)) =
      tmulRight F (tmulRight L e' e) t := by
  have h := congrArg (fun φ ↦ φ.hom ((t ⊗ₜ e) ⊗ₜ e'))
    (Functor.LaxMonoidal.associativity (sectionsFunctor U) F L G)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  -- The associator and whiskerings of `ModuleCat` act on pure tensors as expected, and the
  -- sections functor applies `Hom.app`, so `h` is the claim with `tmulRight` unfolded.
  exact h

/-- The inverse associator `F ⊗ (L ⊗ G) ≅ (F ⊗ L) ⊗ G` sends `t ⊗ (e ⊗ e')` to `(t ⊗ e) ⊗ e'`. -/
@[simp]
theorem associator_inv_app_tmulRight {G : X.Modules} {U : X.Opens} (e' : Γ(G, U))
    (e : Γ(L, U)) (t : Γ(F, U)) :
    (α_ F L G).inv.app U (tmulRight F (tmulRight L e' e) t) =
      tmulRight (F ⊗ L) e' (tmulRight F e t) := by
  rw [← associator_hom_app_tmulRight, Iso.modules_hom_inv_id_app_apply]

/-- Restriction to an open subscheme commutes with tensoring sections: the tensor map
`F|_Y ⊗ L|_Y ⟶ (F ⊗ L)|_Y` of the restriction along an open immersion `j : Y ⟶ X` sends `t ⊗ e`
to `t ⊗ e`. -/
theorem restrictFunctor_μ_app_tmulRight {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {W : Y.Opens} (e : Γ(L.restrict j, W)) (t : Γ(F.restrict j, W)) :
    (Functor.LaxMonoidal.μ (restrictFunctor j) F L).app W (tmulRight (F.restrict j) e t) =
      tmulRight F (L := L) (U := j ''ᵁ W) e t :=
  SheafOfModules.pushforward_μ_app_tmul (restrictRingCatSheafHom j) F L (op W) t e

/-! ### Tensoring with a global section -/

/-- Tensor a module sheaf with a global section of another module sheaf. -/
def tensorWithSection (s : Γ(L, ⊤)) : F ⟶ F ⊗ L :=
  (ρ_ F).inv ≫ F ◁ L.unitHomEquivTop.symm s

/-- Tensoring with a section is the inverse right unitor followed by whiskering. -/
theorem tensorWithSection_def (s : Γ(L, ⊤)) :
    tensorWithSection F s = (ρ_ F).inv ≫ F ◁ L.unitHomEquivTop.symm s :=
  (rfl)

/-- On sections, tensoring with a global section tensors with its restriction to the open. -/
@[simp]
theorem tensorWithSection_app_apply (s : Γ(L, ⊤)) (U : X.Opens) (t : Γ(F, U)) :
    (tensorWithSection F s).app U t = tmulRight F (L.presheaf.map U.leTop.op s) t := by
  simp only [tensorWithSection_def, Hom.comp_app, ConcreteCategory.comp_apply,
    rightUnitor_inv_app_eq_tmulRight]
  refine (whiskerLeft_app_tmulRight F (L.unitHomEquivTop.symm s) _ t).trans ?_
  exact congrArg (fun e ↦ tmulRight F e t)
    ((L.unitHomEquivTop_symm_val_app s U 1).trans (one_smul _ _))

/-- On global sections, tensoring with a global section is the tensor of both sections. -/
@[simp↓] -- Evaluate at the top open before the general restriction formula applies.
theorem tensorWithSection_app_top {Z : Scheme.{u}} {K : Z.Modules}
    (F : Z.Modules) (t : Γ(K, ⊤)) (s : Γ(F, ⊤)) :
    (tensorWithSection F t).app ⊤ s = tmulRight F t s := by
  have ht : K.presheaf.map (⊤ : Z.Opens).leTop.op t = t := by
    rw [show (⊤ : Z.Opens).leTop = 𝟙 _ from Subsingleton.elim _ _, op_id]
    exact congrArg (fun m ↦ m t) (K.presheaf.map_id _)
  exact (tensorWithSection_app_apply F t ⊤ s).trans (congrArg (fun u ↦ tmulRight F u s) ht)

/-- Tensoring by a section and postcomposing on the second factor is tensoring by the image
section. -/
@[reassoc (attr := simp)]
theorem tensorWithSection_comp_whiskerLeft {P : X.Modules} (s : Γ(L, ⊤)) (f : L ⟶ P) :
    tensorWithSection F s ≫ F ◁ f = tensorWithSection F (f.app ⊤ s) := by
  let a : 𝟙_ X.Modules ⟶ L := L.unitHomEquivTop.symm s
  calc
    tensorWithSection F s ≫ F ◁ f = ((ρ_ F).inv ≫ F ◁ a) ≫ F ◁ f := by
      rw [tensorWithSection_def]
    _ = (ρ_ F).inv ≫ F ◁ (a ≫ f) := by rw [whiskerLeft_comp, Category.assoc]
    _ = tensorWithSection F (f.app ⊤ s) := by
      rw [tensorWithSection_def]
      exact congrArg (fun g : 𝟙_ X.Modules ⟶ P ↦ (ρ_ F).inv ≫ F ◁ g)
        (unitHomEquivTop_symm_comp s f)

/-- Tensoring on the right is additive in the section. -/
theorem tensorWithSection_add (s t : Γ(L, ⊤)) :
    tensorWithSection F (s + t) = tensorWithSection F s + tensorWithSection F t := by
  ext U x
  rw [Hom.add_app, AddCommGrpCat.hom_add_apply, tensorWithSection_app_apply,
    tensorWithSection_app_apply, tensorWithSection_app_apply, map_add, tmulRight_add]

/-- Multiplying the section by a global function multiplies the tensor morphism by that
function on its target. -/
theorem tensorWithSection_smul (r : Γ(X, ⊤)) (s : Γ(L, ⊤)) :
    tensorWithSection F (r • s) =
      tensorWithSection F s ≫ globalSectionsSmul (F ⊗ L) r := by
  ext U x
  rw [Hom.comp_app, ConcreteCategory.comp_apply, tensorWithSection_app_apply,
    tensorWithSection_app_apply, Scheme.Modules.map_smul]
  rw [tmulRight_smul, globalSectionsSmul_app, smul_apply]

/-- Tensoring by a section is natural in the first tensor factor. -/
@[reassoc]
theorem tensorWithSection_comp_whiskerRight {P : X.Modules} (s : Γ(L, ⊤)) (f : F ⟶ P) :
    tensorWithSection F s ≫ f ▷ L = f ≫ tensorWithSection P s := by
  let g : 𝟙_ X.Modules ⟶ L := L.unitHomEquivTop.symm s
  rw [tensorWithSection_def, tensorWithSection_def, Category.assoc,
    whisker_exchange f g, ← rightUnitor_inv_naturality_assoc]

/-! ### Bijectivity over a basis section -/

/-- If a global section `s` is a basis of `L` on every open, then tensoring with `s` is bijective
on the sections over every open. -/
private theorem bijective_tmulRight_map_of_forall_bijective (s : Γ(L, ⊤))
    (hs : ∀ W : X.Opens, Function.Bijective fun r : Γ(X, W) ↦ r • L.presheaf.map W.leTop.op s)
    (W : X.Opens) : Function.Bijective (tmulRight F (L.presheaf.map W.leTop.op s)) := by
  let σ : 𝟙_ X.Modules ⟶ L := L.unitHomEquivTop.symm s
  have : IsIso σ := by
    refine Hom.isIso_iff_isIso_app.mpr fun V ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    have hEval : (fun r : Γ(X, V) ↦ σ.app V r) =
        fun r ↦ r • L.presheaf.map V.leTop.op s :=
      funext (L.unitHomEquivTop_symm_val_app s V)
    exact (congrArg Function.Bijective hEval).mpr (hs V)
  have : IsIso (tensorWithSection F s) := by
    rw [tensorWithSection_def]
    exact IsIso.comp_isIso' (ρ_ F).isIso_inv (MonoidalCategory.whiskerLeft_isIso F σ)
  have hb := ConcreteCategory.bijective_of_isIso ((tensorWithSection F s).app W)
  convert hb using 1
  ext t
  exact (tensorWithSection_app_apply F s W t).symm

/-- **Tensoring with a basis section is bijective.** If `e` is a basis of `L` over `U`, that is,
on every open `W ≤ U` every section of `L` is a unique regular multiple of the restriction of
`e`, then `t ↦ t ⊗ e` is a bijection `Γ(F, U) → Γ(F ⊗ L, U)`. -/
theorem bijective_tmulRight {U : X.Opens} (e : Γ(L, U))
    (he : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • L.presheaf.map i.op e) :
    Function.Bijective (tmulRight F e) := by
  -- Restrict to the open subscheme `U`, on which `e` becomes a global basis section.
  let j := U.ι
  let s : Γ(L.restrict j, ⊤) := L.presheaf.map (homOfLE (U.ι_image_le ⊤)).op e
  have hmap (W : U.toScheme.Opens) : (L.restrict j).presheaf.map W.leTop.op s =
      L.presheaf.map (homOfLE (U.ι_image_le W)).op e :=
    (ConcreteCategory.congr_hom
      (L.presheaf.map_comp (homOfLE (U.ι_image_le ⊤)).op (j.opensFunctor.map W.leTop).op) e).symm
  have hs (W : U.toScheme.Opens) : Function.Bijective fun r : Γ(U.toScheme, W) ↦
      r • (L.restrict j).presheaf.map W.leTop.op s := by
    -- Scalars act on the sections of `L|_U` through `Γ(U, W) ≅ Γ(X, j ''ᵁ W)`.
    have hfun : (fun r : Γ(U.toScheme, W) ↦ r • (L.restrict j).presheaf.map W.leTop.op s) =
        (fun r ↦ r • L.presheaf.map (homOfLE (U.ι_image_le W)).op e) ∘ (j.appIso W).inv := by
      funext r
      rw [hmap]
      rfl
    rw [hfun]
    exact (he _ _).comp (ConcreteCategory.bijective_of_isIso _)
  have key (W : U.toScheme.Opens) :
      Function.Bijective (tmulRight F (L.presheaf.map (homOfLE (U.ι_image_le W)).op e)) := by
    have hfun : (tmulRight F (L.presheaf.map (homOfLE (U.ι_image_le W)).op e) :
        Γ(F, j ''ᵁ W) → Γ(F ⊗ L, j ''ᵁ W)) =
          (Functor.LaxMonoidal.μ (restrictFunctor j) F L).app W ∘
            tmulRight (F.restrict j) ((L.restrict j).presheaf.map W.leTop.op s) := by
      funext t
      exact (congrArg (fun a ↦ tmulRight F (U := j ''ᵁ W) a t) (hmap W)).symm.trans
        (restrictFunctor_μ_app_tmulRight F j _ t).symm
    rw [hfun]
    exact (ConcreteCategory.bijective_of_isIso _).comp
      (bijective_tmulRight_map_of_forall_bijective (F.restrict j) s hs W)
  -- Every open `W ≤ U` is the image of an open of the subscheme `U`.
  suffices H : ∀ (W : X.Opens) (hW : W ≤ U),
      Function.Bijective (tmulRight F (L.presheaf.map (homOfLE hW).op e)) by
    simpa using H U le_rfl
  intro W hW
  obtain ⟨W', rfl⟩ : ∃ W' : U.toScheme.Opens, j ''ᵁ W' = W :=
    ⟨j ⁻¹ᵁ W, by
      rw [Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι, inf_eq_right.mpr hW]⟩
  exact key W'

/-! ### Tensor powers of a section -/

/-- The tensor powers `eⁿ ∈ Γ(Lⁿ, U)` of a section `e` of `L` over `U`, for the tensor powers
`Lⁿ = TauCeti.tensorPow L n` nested to the right: `e⁰ = 1` and `eⁿ⁺¹ = e ⊗ eⁿ`. -/
def tensorPowSection {U : X.Opens} (e : Γ(L, U)) : (n : ℕ) → Γ(tensorPow L n, U)
  | 0 => (1 : Γ(X, U))
  | n + 1 => tmulRight L (tensorPowSection e n) e

/-- The zeroth tensor power of a section is the unit section `1` of `𝒪_X`. -/
@[simp]
theorem tensorPowSection_zero {U : X.Opens} (e : Γ(L, U)) :
    tensorPowSection e 0 = (1 : Γ(X, U)) :=
  (rfl)

/-- The tensor power `eⁿ⁺¹` is `e ⊗ eⁿ`. -/
theorem tensorPowSection_succ {U : X.Opens} (e : Γ(L, U)) (n : ℕ) :
    tensorPowSection e (n + 1) = tmulRight L (tensorPowSection e n) e :=
  (rfl)

/-- The product `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections of `L` over `U`, a section of
the tensor power `Lᵐ`, nested to the right as `tensorPowSection`. -/
noncomputable def tensorPowProdSection {U : X.Opens} : {m : ℕ} → (Fin m → Γ(L, U)) →
    Γ(tensorPow L m, U)
  | 0, _ => (1 : Γ(X, U))
  | _ + 1, e => tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0)

/-- The product of the empty family of sections is the unit section `1` of `𝒪_X`. -/
@[simp]
theorem tensorPowProdSection_zero {U : X.Opens} (e : Fin 0 → Γ(L, U)) :
    tensorPowProdSection e = (1 : Γ(X, U)) :=
  (rfl)

/-- The product of `m + 1` sections is `e 0 ⊗ (e 1 ⊗ ⋯)`. -/
theorem tensorPowProdSection_succ {U : X.Opens} {m : ℕ} (e : Fin (m + 1) → Γ(L, U)) :
    tensorPowProdSection e = tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0) :=
  (rfl)

/-- The product of a constant family of `m` sections is the `m`-th tensor power of the section. -/
@[simp]
theorem tensorPowProdSection_const {U : X.Opens} (e : Γ(L, U)) (m : ℕ) :
    tensorPowProdSection (fun _ : Fin m ↦ e) = tensorPowSection e m := by
  induction m with
  | zero => rw [tensorPowSection_zero, tensorPowProdSection_zero]
  | succ m ih =>
    rw [tensorPowSection_succ, ← ih, tensorPowProdSection_succ, Fin.tail_def]

/-- Products of sections commute with restriction. -/
theorem map_tensorPowProdSection {U W : X.Opens} (i : W ⟶ U) {m : ℕ} (e : Fin m → Γ(L, U)) :
    (tensorPow L m).presheaf.map i.op (tensorPowProdSection e) =
      tensorPowProdSection fun a ↦ L.presheaf.map i.op (e a) := by
  induction m with
  -- The restriction maps of the unit `𝒪_X` are those of the structure sheaf, which preserve `1`.
  | zero => exact map_one (X.presheaf.map i.op).hom
  | succ m ih =>
    rw [tensorPowProdSection_succ, map_tmulRight, ih, tensorPowProdSection_succ]
    simp only [Fin.tail_def]

/-- A product of sections is additive in each factor. -/
private theorem tensorPowProdSection_update_add {U : X.Opens} {m : ℕ} (e : Fin m → Γ(L, U))
    (a : Fin m) (y y' : Γ(L, U)) :
    tensorPowProdSection (Function.update e a (y + y')) =
      tensorPowProdSection (Function.update e a y) +
        tensorPowProdSection (Function.update e a y') := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [tensorPowProdSection_succ, tensorPowProdSection_succ, tensorPowProdSection_succ]
    cases a using Fin.cases with
    | zero =>
      simp only [Fin.tail_update_zero, Function.update_self]
      exact map_add _ y y'
    | succ b =>
      simp only [Fin.tail_update_succ, ne_eq, (Fin.succ_ne_zero b).symm, not_false_eq_true,
        Function.update_of_ne]
      rw [ih, tmulRight_add]

/-- A product of sections is homogeneous in each factor. -/
private theorem tensorPowProdSection_update_smul {U : X.Opens} {m : ℕ} (e : Fin m → Γ(L, U))
    (a : Fin m) (c : Γ(X, U)) (y : Γ(L, U)) :
    tensorPowProdSection (Function.update e a (c • y)) =
      c • tensorPowProdSection (Function.update e a y) := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [tensorPowProdSection_succ, tensorPowProdSection_succ]
    cases a using Fin.cases with
    | zero =>
      simp only [Fin.tail_update_zero, Function.update_self]
      exact _root_.map_smul _ c y
    | succ b =>
      simp only [Fin.tail_update_succ, ne_eq, (Fin.succ_ne_zero b).symm, not_false_eq_true,
        Function.update_of_ne]
      rw [ih, tmulRight_smul]

variable (L) in
/-- The product of `m` sections of `L` over `U` as a multilinear map
`Γ(L, U)ᵐ → Γ(Lᵐ, U)` over `Γ(X, U)`: `tensorPowProdSection`. -/
noncomputable def tensorPowProdMultilinear (U : X.Opens) (m : ℕ) :
    MultilinearMap (RingHom.id (Γ(X, U) : Type _)) (fun _ : Fin m ↦ Γ(L, U))
      Γ(tensorPow L m, U) where
  toFun := tensorPowProdSection
  -- the lemmas above are stated for the default decidable equality on `Fin m`
  map_update_add' e a y y' := by convert tensorPowProdSection_update_add e a y y'
  map_update_smul' e a c y := by
    rw [RingHom.id_apply]
    convert tensorPowProdSection_update_smul e a c y

/-- The multilinear map of products of sections is `tensorPowProdSection`. -/
@[simp]
theorem tensorPowProdMultilinear_apply {U : X.Opens} {m : ℕ} (e : Fin m → Γ(L, U)) :
    tensorPowProdMultilinear L U m e = tensorPowProdSection e :=
  (rfl)

/-- The tensor powers of `r • e` are `(r • e)ⁿ = rⁿ • eⁿ`: the case of a constant family of
`MultilinearMap.map_smul_univ` for `tensorPowProdMultilinear`. -/
theorem tensorPowSection_smul {U : X.Opens} (r : Γ(X, U)) (e : Γ(L, U)) (n : ℕ) :
    tensorPowSection (r • e) n = r ^ n • tensorPowSection e n := by
  simpa only [tensorPowProdMultilinear_apply, tensorPowProdSection_const, RingHom.id_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (tensorPowProdMultilinear L U n).map_smul_univ (fun _ ↦ r) fun _ ↦ e

/-- Tensor powers of sections commute with restriction: the case of a constant family of
`map_tensorPowProdSection`. -/
theorem map_tensorPowSection {U W : X.Opens} (i : W ⟶ U) (e : Γ(L, U)) (n : ℕ) :
    (tensorPow L n).presheaf.map i.op (tensorPowSection e n) =
      tensorPowSection (L.presheaf.map i.op e) n := by
  simpa only [tensorPowProdSection_const] using map_tensorPowProdSection i fun _ : Fin n ↦ e

/-- Tensoring with `eⁿ` commutes with restriction. -/
theorem map_tmulRight_tensorPowSection {U W : X.Opens} (i : W ⟶ U) (e : Γ(L, U)) (n : ℕ)
    (t : Γ(F, U)) :
    (F ⊗ tensorPow L n).presheaf.map i.op (tmulRight F (tensorPowSection e n) t) =
      tmulRight F (tensorPowSection (L.presheaf.map i.op e) n) (F.presheaf.map i.op t) := by
  rw [map_tmulRight, map_tensorPowSection]

/-- Tensoring with `(r • e)ⁿ` is tensoring with `eⁿ` after multiplication by `rⁿ`. -/
theorem tmulRight_tensorPowSection_smul {U : X.Opens} (r : Γ(X, U)) (e : Γ(L, U)) (n : ℕ)
    (t : Γ(F, U)) :
    tmulRight F (tensorPowSection (r • e) n) t =
      tmulRight F (tensorPowSection e n) (r ^ n • t) := by
  rw [tensorPowSection_smul, tmulRight_smul, LinearMap.map_smul]

/-- The block decomposition `Lᵐ ⊗ Lⁿ ≅ Lⁿ⁺ᵐ` sends `eᵐ ⊗ eⁿ` to `eⁿ⁺ᵐ`. -/
@[simp]
theorem tensorPowAddIso_hom_app_tmulRight_tensorPowSection {U : X.Opens} (e : Γ(L, U))
    (m n : ℕ) :
    (tensorPowAddIso L m n).hom.app U
        (tmulRight (tensorPow L m) (tensorPowSection e n) (tensorPowSection e m)) =
      tensorPowSection e (n + m) := by
  induction m with
  | zero =>
    rw [tensorPowAddIso_zero]
    exact (leftUnitor_hom_app_tmulRight (1 : Γ(X, U)) (tensorPowSection e n)).trans
      (one_smul _ _)
  | succ m ih =>
    rw [tensorPowAddIso_succ_hom, Hom.comp_app, ConcreteCategory.comp_apply,
      tensorPowSection_succ, associator_hom_app_tmulRight, whiskerLeft_app_tmulRight, ih]
    -- `n + (m + 1)` is definitionally `n + m + 1`, the index of the recursive step.
    rfl

/-- **Tensoring with powers of a section is multiplicative.** Tensoring `t ⊗ eᵐ` further with
`eⁿ` gives `t ⊗ eⁿ⁺ᵐ`, after the identification `(F ⊗ Lᵐ) ⊗ Lⁿ ≅ F ⊗ Lⁿ⁺ᵐ` given by the
associator and the block decomposition of tensor powers. -/
theorem tmulRight_tensorPowSection_add {U : X.Opens} (e : Γ(L, U)) (m n : ℕ) (t : Γ(F, U)) :
    tmulRight F (tensorPowSection e (n + m)) t =
      ((α_ F (tensorPow L m) (tensorPow L n)).hom ≫ F ◁ (tensorPowAddIso L m n).hom).app U
        (tmulRight (F ⊗ tensorPow L m) (tensorPowSection e n)
          (tmulRight F (tensorPowSection e m) t)) := by
  rw [Hom.comp_app, ConcreteCategory.comp_apply, associator_hom_app_tmulRight,
    whiskerLeft_app_tmulRight, tensorPowAddIso_hom_app_tmulRight_tensorPowSection]

/-- If `e` is a basis of `L` over `U`, then `eⁿ` is a basis of `Lⁿ` over `U`. -/
theorem bijective_smul_tensorPowSection {U : X.Opens} (e : Γ(L, U))
    (he : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • L.presheaf.map i.op e) (n : ℕ)
    (W : X.Opens) (i : W ⟶ U) :
    Function.Bijective fun r : Γ(X, W) ↦ r • (tensorPow L n).presheaf.map i.op
      (tensorPowSection e n) := by
  induction n generalizing W with
  | zero =>
    have hfun : (fun r : Γ(X, W) ↦ r • (tensorPow L 0).presheaf.map i.op
        (tensorPowSection e 0)) = id := by
      funext r
      -- On sections of the unit `𝒪_X`, the scalar action is multiplication of functions.
      exact (congrArg (r • ·) (map_one (X.presheaf.map i.op).hom)).trans (mul_one r)
    rw [hfun]
    exact Function.bijective_id
  | succ n ih =>
    -- `r • (e ⊗ eⁿ) = (r • e) ⊗ eⁿ`, a composite of two bijections.
    have hfun : (fun r : Γ(X, W) ↦ r • (tensorPow L (n + 1)).presheaf.map i.op
        (tensorPowSection e (n + 1))) =
          tmulRight L ((tensorPow L n).presheaf.map i.op (tensorPowSection e n)) ∘
            fun r ↦ r • L.presheaf.map i.op e := by
      funext r
      rw [Function.comp_apply, tensorPowSection_succ, map_tmulRight]
      exact (LinearMap.map_smul _ r _).symm
    rw [hfun]
    refine (bijective_tmulRight L _ fun W' j ↦ ?_).comp (he W i)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    exact ih W' (j ≫ i)

/-- **Tensoring with a power of a basis section is bijective.** If `e` is a basis of `L` over
`U`, then `t ↦ t ⊗ eⁿ` is a bijection `Γ(F, U) → Γ(F ⊗ Lⁿ, U)` for every `n`. -/
theorem bijective_tmulRight_tensorPowSection {U : X.Opens} (e : Γ(L, U))
    (he : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • L.presheaf.map i.op e) (n : ℕ) :
    Function.Bijective (tmulRight F (tensorPowSection e n)) :=
  bijective_tmulRight F _ (bijective_smul_tensorPowSection e he n)

/-! ### Products of sections of tensor powers -/

section Mul

variable {U : X.Opens} {m n : ℕ}

/-- The product `s t ∈ Γ(Lⁿ⁺ᵐ, U)` of sections `s ∈ Γ(Lᵐ, U)` and `t ∈ Γ(Lⁿ, U)`: the image of
`s ⊗ t` under the block decomposition `Lᵐ ⊗ Lⁿ ≅ Lⁿ⁺ᵐ` (`TauCeti.tensorPowAddIso`). -/
def mulTensorPowSections (s : Γ(tensorPow L m, U)) (t : Γ(tensorPow L n, U)) :
    Γ(tensorPow L (n + m), U) :=
  (tensorPowAddIso L m n).hom.app U (tmulRight (tensorPow L m) t s)

/-- The product of sections of tensor powers is the image of `s ⊗ t` under the block
decomposition of tensor powers. -/
theorem mulTensorPowSections_def (s : Γ(tensorPow L m, U)) (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections s t = (tensorPowAddIso L m n).hom.app U (tmulRight (tensorPow L m) t s) :=
  (rfl)

/-- The product of sections of tensor powers is linear in the first factor. -/
@[simp]
theorem mulTensorPowSections_smul_left (r : Γ(X, U)) (s : Γ(tensorPow L m, U))
    (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections (r • s) t = r • mulTensorPowSections s t := by
  rw [mulTensorPowSections_def, mulTensorPowSections_def, LinearMap.map_smul, Hom.app_smul]

/-- The product of sections of tensor powers is linear in the second factor. -/
@[simp]
theorem mulTensorPowSections_smul_right (r : Γ(X, U)) (s : Γ(tensorPow L m, U))
    (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections s (r • t) = r • mulTensorPowSections s t := by
  rw [mulTensorPowSections_def, mulTensorPowSections_def, tmulRight_smul, Hom.app_smul]

/-- The product of sections of tensor powers is additive in the first factor. -/
@[simp]
theorem mulTensorPowSections_add_left (s₁ s₂ : Γ(tensorPow L m, U)) (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections (s₁ + s₂) t = mulTensorPowSections s₁ t + mulTensorPowSections s₂ t := by
  simp only [mulTensorPowSections_def, map_add]

/-- The product of sections of tensor powers is additive in the second factor. -/
@[simp]
theorem mulTensorPowSections_add_right (s : Γ(tensorPow L m, U)) (t₁ t₂ : Γ(tensorPow L n, U)) :
    mulTensorPowSections s (t₁ + t₂) = mulTensorPowSections s t₁ + mulTensorPowSections s t₂ := by
  simp only [mulTensorPowSections_def, tmulRight_add, map_add]

/-- The product of sections of tensor powers vanishes when the first factor is zero. -/
@[simp]
theorem mulTensorPowSections_zero_left (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections (0 : Γ(tensorPow L m, U)) t = 0 := by
  simp only [mulTensorPowSections_def, map_zero]

/-- The product of sections of tensor powers vanishes when the second factor is zero. -/
@[simp]
theorem mulTensorPowSections_zero_right (s : Γ(tensorPow L m, U)) :
    mulTensorPowSections s (0 : Γ(tensorPow L n, U)) = 0 := by
  simp only [mulTensorPowSections_def, tmulRight_zero, map_zero]

/-- The product with a section of degree zero, that is a regular function `r`, is multiplication
by `r`. -/
theorem mulTensorPowSections_degree_zero_left (r : Γ(X, U)) (t : Γ(tensorPow L n, U)) :
    mulTensorPowSections (L := L) (m := 0) r t = r • t :=
  -- `tensorPow L 0` is the monoidal unit by definition, so the left unitor applies to `r`.
  ((mulTensorPowSections_def (L := L) (m := 0) r t).trans
    (congrArg (fun e ↦ e.hom.app U (tmulRight (tensorPow L 0) t r))
      (tensorPowAddIso_zero L n))).trans (leftUnitor_hom_app_tmulRight r t)

/-- The product of the powers `eᵐ` and `eⁿ` of a section is `eⁿ⁺ᵐ`. -/
@[simp]
theorem mulTensorPowSections_tensorPowSection (e : Γ(L, U)) (m n : ℕ) :
    mulTensorPowSections (tensorPowSection e m) (tensorPowSection e n) =
      tensorPowSection e (n + m) :=
  tensorPowAddIso_hom_app_tmulRight_tensorPowSection e m n

/-- In a frame `e`, the product of `a eᵐ` and `b eⁿ` is `(a b) eⁿ⁺ᵐ`. -/
theorem mulTensorPowSections_smul_tensorPowSection (e : Γ(L, U)) (a b : Γ(X, U)) (m n : ℕ) :
    mulTensorPowSections (a • tensorPowSection e m) (b • tensorPowSection e n) =
      (a * b) • tensorPowSection e (n + m) := by
  rw [mulTensorPowSections_smul_left, mulTensorPowSections_smul_right,
    mulTensorPowSections_tensorPowSection, smul_smul]

/-- Products of sections of tensor powers commute with restriction to a smaller open. -/
@[simp]
theorem map_mulTensorPowSections {V : X.Opens} (i : V ⟶ U) (s : Γ(tensorPow L m, U))
    (t : Γ(tensorPow L n, U)) :
    (tensorPow L (n + m)).presheaf.map i.op (mulTensorPowSections s t) =
      mulTensorPowSections ((tensorPow L m).presheaf.map i.op s)
        ((tensorPow L n).presheaf.map i.op t) := by
  rw [mulTensorPowSections_def, mulTensorPowSections_def,
    ← (tensorPowAddIso L m n).hom.naturality_apply, map_tmulRight]

end Mul

end

section Coefficients

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]

/-- If tensoring with a section `e` is injective, a linear combination of independent
sections tensored with `e` is nonzero when its coefficients are not all zero. -/
theorem sum_tmulRight_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι]
    {F L : Z.Modules} {s : ι → Γ(F, ⊤)} (hs : LinearIndependent R s)
    (e : Γ(L, ⊤)) (he : Function.Injective (tmulRight F e))
    {c : ι → R} (hc : ∃ i, c i ≠ 0) : (∑ i, tmulRight F (c i • e) (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  intro h
  have hzero : ∑ j, c j • s j = 0 := by
    apply he
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    rw [base_smul_globalSections R Z F, base_smul_globalSections R Z L,
      (tmulRight F e).map_smul, tmulRight_smul F]
  exact hi ((linearIndependent_iff'.mp hs) Finset.univ c hzero i (Finset.mem_univ i))

end Coefficients

end AlgebraicGeometry.Scheme.Modules
