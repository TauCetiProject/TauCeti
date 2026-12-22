/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Abelian
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.FlatPullback
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Gluing

/-!
# Kernels of coherent formal modules glue, and the abelian category on a noetherian completion

Let `𝒰` be a locally directed open cover of an adic thickening system `𝔛`. Suppose coherent formal
modules on every member `X i` of the cover have kernels, and restriction along the transition
morphisms `X i ⟶ X j` preserves them. Then coherent formal modules on `𝔛` have kernels: the kernels
of the restrictions of a morphism `φ` to the members of the cover form a gluing datum, because
restriction preserves them, and the glued module is a kernel of `φ`
(`CoherentFormalModule.exists_isLimit_kernelFork`). By construction its restrictions are the kernels
on the members, so restriction to the members of the cover preserves kernels
(`CoherentFormalModule.preservesLimit_pullback_f`). Cokernels are levelwise and preserved by every
pullback, so restriction preserves the coimage-image comparison of `φ`. Being an isomorphism is
local, so if coherent formal modules on every member form an abelian category, so do coherent
formal modules on `𝔛` (`CoherentFormalModule.abelianOfDirectedOpenCover`).

For a locally noetherian scheme `X` and an ideal sheaf `I`, the formal completions of the affine
opens of `X` form such a cover of the formal completion `X/V(I)`
(`Scheme.formalCompletion.directedAffineCover`). On each of them coherent formal modules form an
abelian category, being equivalent to finite modules over a noetherian complete ring, and
restriction between affine opens is exact, being flat base change
(`Scheme.formalCompletion.preservesFiniteLimits_pullback_map`). Hence **coherent formal modules on
the formal completion of a locally noetherian scheme form an abelian category**
(`Scheme.formalCompletion.coherentFormalModuleAbelian`, Stacks, Lemma 30.23.2, stated there for
noetherian schemes). Kernels in this category are generally not computed levelwise: multiplication
by `t` on `k⟦t⟧` is a monomorphism of coherent formal modules on the completion of the affine line
at the origin, but its reduction modulo `t` is zero.

## Main definitions

* `CoherentFormalModule.abelianOfDirectedOpenCover`: the abelian structure on coherent formal
  modules on `𝔛`, glued from abelian structures on the members of a locally directed open cover
  whose transition morphisms preserve kernels.
* `Scheme.formalCompletion.coherentFormalModuleAbelian`: coherent formal modules on the formal
  completion of a locally noetherian scheme form an abelian category.

## Main results

* `CoherentFormalModule.exists_isLimit_kernelFork`: every morphism of coherent formal modules on
  `𝔛` has a kernel whose restrictions to the members of the cover are kernels.
* `CoherentFormalModule.hasKernels_of_directedOpenCover` and
  `CoherentFormalModule.preservesLimit_pullback_f`: coherent formal modules on `𝔛` have kernels,
  and restriction to the members of the cover preserves them.

## References

* [Stacks Project, Section 30.23](https://stacks.math.columbia.edu/tag/087W), Lemma 30.23.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

noncomputable section

variable {𝔛 : AdicThickeningSystem.{u}}

/-! ### Coherence of the restriction isomorphisms -/

section Coherence

variable {𝔄 𝔅 ℭ 𝔇 : AdicThickeningSystem.{u}}

/-- Pulling back along `f` and then along `g` is pulling back along any morphism `f'` equal to
`g ≫ f`: the composition isomorphism `pullbackComp g f`, transported along `g ≫ f = f'`. -/
private def pullbackCompOfEq {g : 𝔄 ⟶ 𝔅} {f : 𝔅 ⟶ ℭ} {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f') :
    pullback f ⋙ pullback g ≅ pullback f' :=
  pullbackComp g f ≪≫ eqToIso (by rw [w])

/-- The components of `pullbackCompOfEq` are those of `pullbackComp`, transported. -/
private lemma pullbackCompOfEq_hom_app {g : 𝔄 ⟶ 𝔅} {f : 𝔅 ⟶ ℭ} {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f')
    (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      (pullbackComp g f).hom.app M ≫ eqToHom (by rw [w]) := by
  simp [pullbackCompOfEq, CategoryTheory.eqToHom_app]

/-- The restriction isomorphisms only depend on the composite, up to transport along an
equality of the first morphisms. -/
private lemma pullbackCompOfEq_hom_app_of_eq {g g' : 𝔄 ⟶ 𝔅} (hg : g = g') {f : 𝔅 ⟶ ℭ}
    {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f') (w' : g' ≫ f = f') (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      eqToHom (by subst hg; rfl) ≫ (pullbackCompOfEq w').hom.app M := by
  subst hg
  simp

/-- Pullback along a morphism equal to the identity is the identity, through `pullbackId`. -/
private lemma pullbackCompOfEq_hom_app_of_eq_id {g : 𝔄 ⟶ 𝔄} (hg : g = 𝟙 𝔄) {f f' : 𝔄 ⟶ ℭ}
    (w : g ≫ f = f') (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      eqToHom (by subst hg; rfl) ≫ (pullbackId 𝔄).hom.app ((pullback f).obj M) ≫
        eqToHom (by subst hg w; simp) := by
  subst hg w
  simp [pullbackCompOfEq_hom_app, pullbackComp_id_left_hom_app]

/-- The **associativity of the restriction isomorphisms**: restricting along `c`, then along `b`,
then along `a` is restricting along `a ≫ b ≫ c`, whichever two steps are composed first. -/
private lemma pullbackCompOfEq_assoc {a : 𝔄 ⟶ 𝔅} {b : 𝔅 ⟶ ℭ} {c : ℭ ⟶ 𝔇} {bc : 𝔅 ⟶ 𝔇}
    {ab : 𝔄 ⟶ ℭ} {abc : 𝔄 ⟶ 𝔇} (w₁ : b ≫ c = bc) (w₂ : a ≫ bc = abc) (w₃ : a ≫ b = ab)
    (w₄ : ab ≫ c = abc) (M : CoherentFormalModule 𝔇) :
    (pullback a).map ((pullbackCompOfEq w₁).hom.app M) ≫ (pullbackCompOfEq w₂).hom.app M =
      (pullbackCompOfEq w₃).hom.app ((pullback c).obj M) ≫ (pullbackCompOfEq w₄).hom.app M := by
  subst w₁ w₂ w₃
  simp only [pullbackCompOfEq_hom_app, eqToHom_refl, Category.comp_id]
  rw [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]

end Coherence

/-! ### Gluing kernels -/

section Kernels

variable (𝒰 : 𝔛.DirectedOpenCover) [∀ i, HasKernels (CoherentFormalModule (𝒰.X i))]
  [∀ (i j : 𝒰.I₀) (h : i ≤ j), PreservesLimitsOfShape WalkingParallelPair (pullback (𝒰.trans h))]
  {M N : CoherentFormalModule 𝔛} (φ : M ⟶ N)

/-- The restriction of a kernel of the restriction of `φ` to `X j` along `i ≤ j` is a kernel of the
restriction of `φ` to `X i`. -/
private def kernelRestrictIso {i j : 𝒰.I₀} (h : i ≤ j) :
    (pullback (𝒰.trans h)).obj (kernel ((pullback (𝒰.f j)).map φ)) ≅
      kernel ((pullback (𝒰.f i)).map φ) :=
  PreservesKernel.iso (pullback (𝒰.trans h)) _ ≪≫
    kernel.mapIso _ _ ((pullbackCompOfEq (𝒰.trans_f h)).app M)
      ((pullbackCompOfEq (𝒰.trans_f h)).app N) ((pullbackCompOfEq (𝒰.trans_f h)).hom.naturality φ)

/-- The identification `kernelRestrictIso` is compatible with the kernel inclusions. -/
@[reassoc]
private lemma kernelRestrictIso_hom_ι {i j : 𝒰.I₀} (h : i ≤ j) :
    (kernelRestrictIso 𝒰 φ h).hom ≫ kernel.ι ((pullback (𝒰.f i)).map φ) =
      (pullback (𝒰.trans h)).map (kernel.ι ((pullback (𝒰.f j)).map φ)) ≫
        (pullbackCompOfEq (𝒰.trans_f h)).hom.app M := by
  simp [kernelRestrictIso]

/-- Pullback along equal morphisms of adic thickening systems, through the `eqToHom` between the
pulled back modules: `eqToHom_naturality` for the maps `(pullback g).map a`. -/
-- Rewriting with `eqToHom_naturality` directly in `kernelRestrictIso_trans` makes the kernel's
-- check of that proof time out; stating the instance once here avoids it.
@[reassoc]
private lemma pullback_map_comp_eqToHom {𝔄 𝔅 : AdicThickeningSystem.{u}} {g g' : 𝔄 ⟶ 𝔅}
    (hg : g = g') {P Q : CoherentFormalModule 𝔅} (a : P ⟶ Q) :
    (pullback g).map a ≫ eqToHom (by rw [hg]) = eqToHom (by rw [hg]) ≫ (pullback g').map a :=
  eqToHom_naturality (fun g ↦ (pullback g).map a) hg

/-- The identifications of the restricted kernels along `i ≤ i` are the identities. -/
private lemma kernelRestrictIso_refl (i : 𝒰.I₀) :
    (kernelRestrictIso 𝒰 φ (le_refl i)).hom =
      eqToHom (by rw [𝒰.trans_rfl]) ≫
        (pullbackId (𝒰.X i)).hom.app (kernel ((pullback (𝒰.f i)).map φ)) := by
  rw [← cancel_mono (kernel.ι ((pullback (𝒰.f i)).map φ)), kernelRestrictIso_hom_ι,
    pullbackCompOfEq_hom_app_of_eq_id (𝒰.trans_rfl i),
    pullback_map_comp_eqToHom_assoc (𝒰.trans_rfl i), (pullbackId _).hom.naturality_assoc]
  simp

/-- The identifications of the restricted kernels satisfy the cocycle condition. -/
private lemma kernelRestrictIso_trans {i j k : 𝒰.I₀} (h : i ≤ j) (h' : j ≤ k) :
    (kernelRestrictIso 𝒰 φ (h.trans h')).hom =
      eqToHom (by rw [𝒰.trans_trans]) ≫
        (pullbackComp (𝒰.trans h) (𝒰.trans h')).inv.app _ ≫
          (pullback (𝒰.trans h)).map (kernelRestrictIso 𝒰 φ h').hom ≫
            (kernelRestrictIso 𝒰 φ h).hom := by
  rw [← cancel_mono (kernel.ι ((pullback (𝒰.f i)).map φ)), kernelRestrictIso_hom_ι]
  simp only [Category.assoc, kernelRestrictIso_hom_ι]
  rw [← Functor.map_comp_assoc, kernelRestrictIso_hom_ι, Functor.map_comp_assoc,
    pullbackCompOfEq_assoc (𝒰.trans_f h') (𝒰.trans_f h) rfl
      (by rw [← 𝒰.trans_trans, 𝒰.trans_f]),
    pullbackCompOfEq_hom_app (rfl : 𝒰.trans h ≫ 𝒰.trans h' = _), eqToHom_refl, Category.comp_id,
    ← Functor.comp_map, ← (pullbackComp (𝒰.trans h) (𝒰.trans h')).inv.naturality_assoc,
    Iso.inv_hom_id_app_assoc, pullbackCompOfEq_hom_app_of_eq (𝒰.trans_trans h h') _
      (by rw [← 𝒰.trans_trans, 𝒰.trans_f]),
    ← pullback_map_comp_eqToHom_assoc (𝒰.trans_trans h h')]

/-- `kernelRestrictIso_refl`, level by level, in the form of `GlueData.iso_refl`. -/
private lemma kernelRestrictIso_refl_app (i : 𝒰.I₀) (n : ℕ) :
    (kernelRestrictIso 𝒰 φ (le_refl i)).hom.app n =
      (Scheme.Modules.pullbackCongr (𝒰.trans_rfl_app i n)).hom.app
          ((kernel ((pullback (𝒰.f i)).map φ)).obj n) ≫
        (Scheme.Modules.pullbackId _).hom.app ((kernel ((pullback (𝒰.f i)).map φ)).obj n) := by
  rw [kernelRestrictIso_refl 𝒰 φ i, comp_app, eqToHom_app, pullbackId_hom_app_app]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, CategoryTheory.eqToHom_app]
  -- Both `eqToHom`s are between the same modules, written differently.
  rfl

/-- `kernelRestrictIso_trans`, level by level, in the form of `GlueData.iso_trans`. -/
private lemma kernelRestrictIso_trans_app {i j k : 𝒰.I₀} (h : i ≤ j) (h' : j ≤ k) (n : ℕ) :
    (kernelRestrictIso 𝒰 φ (h.trans h')).hom.app n =
      (Scheme.Modules.pullbackCongr (𝒰.trans_trans_app h h' n)).hom.app
          ((kernel ((pullback (𝒰.f k)).map φ)).obj n) ≫
        (Scheme.Modules.pullbackComp ((𝒰.trans h).app n) ((𝒰.trans h').app n)).inv.app
          ((kernel ((pullback (𝒰.f k)).map φ)).obj n) ≫
          (Scheme.Modules.pullback ((𝒰.trans h).app n)).map
            ((kernelRestrictIso 𝒰 φ h').hom.app n) ≫
            (kernelRestrictIso 𝒰 φ h).hom.app n := by
  rw [kernelRestrictIso_trans 𝒰 φ h h', comp_app, comp_app, comp_app, eqToHom_app,
    pullbackComp_inv_app_app, pullback_map_app]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, CategoryTheory.eqToHom_app]
  -- Both `eqToHom`s are between the same modules, written differently.
  rfl

/-- The kernels of the restrictions of `φ` to the members of the cover, glued along the
identifications `kernelRestrictIso`. -/
private def kernelGlueData : GlueData 𝒰 where
  obj i := kernel ((pullback (𝒰.f i)).map φ)
  iso h := kernelRestrictIso 𝒰 φ h
  iso_refl := kernelRestrictIso_refl_app 𝒰 φ
  iso_trans := kernelRestrictIso_trans_app 𝒰 φ

/-- The kernels of the restrictions of `φ` to the members of the cover glue to a coherent formal
module on `𝔛`. -/
private lemma exists_pullback_iso_kernel : ∃ (K : CoherentFormalModule 𝔛)
    (e : ∀ i, (pullback (𝒰.f i)).obj K ≅ kernel ((pullback (𝒰.f i)).map φ)),
    ∀ {i j : 𝒰.I₀} (h : i ≤ j), (pullback (𝒰.trans h)).map (e j).hom ≫
      (kernelRestrictIso 𝒰 φ h).hom = (pullbackCompOfEq (𝒰.trans_f h)).hom.app K ≫ (e i).hom :=
  have ⟨K, e, he⟩ := (kernelGlueData 𝒰 φ).exists_pullback_iso
  ⟨K, e, fun h ↦ by rw [pullbackCompOfEq_hom_app, Category.assoc]; exact he h⟩

/-- **Kernels of coherent formal modules glue.** Let `𝒰` be a locally directed open cover of an
adic thickening system `𝔛` such that coherent formal modules on the members of the cover have
kernels, preserved by restriction along the transition morphisms. Then every morphism `φ` of
coherent formal modules on `𝔛` has a kernel whose restrictions to the members of the cover are
kernels of the restrictions of `φ`. -/
theorem exists_isLimit_kernelFork :
    ∃ c : KernelFork φ, Nonempty (IsLimit c) ∧
      ∀ i, Nonempty (IsLimit (c.map (pullback (𝒰.f i)))) := by
  obtain ⟨K, e, he⟩ := exists_pullback_iso_kernel 𝒰 φ
  have hfaith := jointlyFaithful_pullback_of_isOpenCover_opensRange 𝒰.f
    fun n ↦ (𝒰.levelCover n).isOpenCover_opensRange
  -- Morphisms into the restrictions of `M` and `K` glue if they are compatible with the
  -- restriction isomorphisms.
  have glue {P Q : CoherentFormalModule 𝔛}
      (χ : ∀ i, (pullback (𝒰.f i)).obj P ⟶ (pullback (𝒰.f i)).obj Q)
      (hχ : ∀ {i j : 𝒰.I₀} (h : i ≤ j), (pullback (𝒰.trans h)).map (χ j) ≫
        (pullbackCompOfEq (𝒰.trans_f h)).hom.app Q =
          (pullbackCompOfEq (𝒰.trans_f h)).hom.app P ≫ χ i) :
      ∃! χ' : P ⟶ Q, ∀ i, (pullback (𝒰.f i)).map χ' = χ i :=
    existsUnique_pullback_map_eq 𝒰 χ fun h ↦ by
      simpa only [pullbackCompOfEq_hom_app, Category.assoc] using hχ h
  -- The restrictions of the inclusion of `K` into `M` are the kernel inclusions.
  have hψ {i j : 𝒰.I₀} (h : i ≤ j) :
      (pullback (𝒰.trans h)).map ((e j).hom ≫ kernel.ι ((pullback (𝒰.f j)).map φ)) ≫
          (pullbackCompOfEq (𝒰.trans_f h)).hom.app M =
        (pullbackCompOfEq (𝒰.trans_f h)).hom.app K ≫
          (e i).hom ≫ kernel.ι ((pullback (𝒰.f i)).map φ) := by
    rw [Functor.map_comp, Category.assoc, ← kernelRestrictIso_hom_ι, reassoc_of% (he h)]
  obtain ⟨ι, hι, -⟩ := glue _ hψ
  have hιφ : ι ≫ φ = 0 := hfaith.map_injective fun i ↦ by
    rw [Functor.map_comp, hι, Functor.map_zero, Category.assoc, kernel.condition, comp_zero]
  -- A morphism `g` to `M` killed by `φ` lifts to `K`, glued from the lifts on the cover.
  have hlift {T : CoherentFormalModule 𝔛} (g : T ⟶ M) (hg : g ≫ φ = 0) :
      ∃! m : T ⟶ K, ∀ i, (pullback (𝒰.f i)).map m =
        kernel.lift ((pullback (𝒰.f i)).map φ) ((pullback (𝒰.f i)).map g)
          (by rw [← Functor.map_comp, hg, Functor.map_zero]) ≫ (e i).inv := by
    refine glue _ fun {i j} h ↦ ?_
    rw [← cancel_mono ((e i).hom ≫ kernel.ι ((pullback (𝒰.f i)).map φ)), Category.assoc,
      ← hψ h, ← Functor.map_comp_assoc]
    simpa using ((pullbackCompOfEq (𝒰.trans_f h)).hom.naturality g)
  refine ⟨KernelFork.ofι ι hιφ, ⟨KernelFork.IsLimit.ofι _ _
    (fun g hg ↦ (hlift g hg).exists.choose) (fun g hg ↦ ?_) (fun g hg m hm ↦ ?_)⟩, fun i ↦ ⟨?_⟩⟩
  · refine hfaith.map_injective fun i ↦ ?_
    rw [Functor.map_comp, (hlift g hg).exists.choose_spec i, hι]
    simp
  · refine (hlift g hg).unique (fun i ↦ ?_) (hlift g hg).exists.choose_spec
    rw [← cancel_mono ((e i).hom ≫ kernel.ι ((pullback (𝒰.f i)).map φ)), ← hι,
      ← Functor.map_comp, hm]
    simp [hι]
  · refine IsLimit.ofIsoLimit (kernelIsKernel ((pullback (𝒰.f i)).map φ))
      (Fork.ext (e i).symm ?_)
    simp [hι]

/-- Restriction to the members of a locally directed open cover preserves kernels, if coherent
formal modules on the members have kernels, preserved by restriction along the transition
morphisms of the cover. -/
theorem preservesLimit_pullback_f (i : 𝒰.I₀) :
    PreservesLimit (parallelPair φ 0) (pullback (𝒰.f i)) :=
  have ⟨_, ⟨hc⟩, hci⟩ := exists_isLimit_kernelFork 𝒰 φ
  preservesLimit_of_preserves_limit_cone hc
    ((KernelFork.isLimitMapConeEquiv _ (pullback (𝒰.f i))).symm (hci i).some)

end Kernels

/-! ### The abelian structure -/

variable (𝒰 : 𝔛.DirectedOpenCover) [∀ i, HasKernels (CoherentFormalModule (𝒰.X i))]
  [∀ (i j : 𝒰.I₀) (h : i ≤ j), PreservesLimitsOfShape WalkingParallelPair (pullback (𝒰.trans h))]

include 𝒰 in
/-- Coherent formal modules on `𝔛` have kernels, if they have kernels on the members of a locally
directed open cover, preserved by restriction along its transition morphisms. -/
theorem hasKernels_of_directedOpenCover : HasKernels (CoherentFormalModule 𝔛) where
  has_limit φ :=
    have ⟨_, ⟨hc⟩, _⟩ := exists_isLimit_kernelFork 𝒰 φ
    ⟨⟨⟨_, hc⟩⟩⟩

/-- **Abelian categories of coherent formal modules glue.** Let `𝒰` be a locally directed open
cover of an adic thickening system `𝔛`. If coherent formal modules on the members of `𝒰` have
kernels, restriction along the transition morphisms of `𝒰` preserves them, and all their
coimage-image comparisons are isomorphisms, then coherent formal modules on `𝔛` form an abelian
category: kernels glue, and the coimage-image comparison of a morphism restricts to that of its
restriction to each member. -/
-- `@[expose]` lets instance search see that this abelian structure extends the preadditive
-- structure of `CoherentFormalModule 𝔛`; otherwise `Balanced` and `HasHomology`, which are derived
-- from it, are not found in importing modules.
@[expose, instance_reducible]
def abelianOfDirectedOpenCover
    (h𝒰 : ∀ i {M N : CoherentFormalModule (𝒰.X i)} (φ : M ⟶ N),
      IsIso (Abelian.coimageImageComparison φ)) :
    Abelian (CoherentFormalModule 𝔛) :=
  have := hasKernels_of_directedOpenCover 𝒰
  have : ∀ {M N : CoherentFormalModule 𝔛} (φ : M ⟶ N),
      IsIso (Abelian.coimageImageComparison φ) := fun φ ↦ by
    refine (isIso_iff_of_isOpenCover_opensRange 𝒰.f
      (fun n ↦ (𝒰.levelCover n).isOpenCover_opensRange) _).mpr fun i ↦ ?_
    have := preservesLimit_pullback_f 𝒰 φ i
    have := preservesLimit_pullback_f 𝒰 (cokernel.π φ) i
    have := h𝒰 i ((pullback (𝒰.f i)).map φ)
    have e := Abelian.PreservesCoimage.hom_coimageImageComparison (pullback (𝒰.f i)) φ
    rw [eq_comm, ← Iso.eq_comp_inv, Category.assoc] at e
    rw [e]
    infer_instance
  Abelian.ofCoimageImageComparisonIsIso

end

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-! ### Formal completions of locally noetherian schemes -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry AdicThickeningSystem IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Restriction of coherent formal modules along the inclusion of affine opens `U ≤ V` of a locally
noetherian scheme preserves finite limits; the ideal sheaf on `U` is any one equal to the
restriction of that on `V`. -/
private lemma preservesFiniteLimits_pullback_map_of_eq {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V] (f : U ⟶ V) [Flat f] (I : V.IdealSheafData)
    (J : U.IdealSheafData) (hJ : I.comap f = J) :
    PreservesFiniteLimits (CoherentFormalModule.pullback (map (I := J) f hJ.le)) := by
  subst hJ
  infer_instance

/-- **Coherent formal modules on the formal completion of a locally noetherian scheme form an
abelian category** (Stacks, Lemma 30.23.2). For a locally noetherian scheme `X` and an ideal sheaf
`I`, coherent formal modules on the formal completions of the affine opens of `X` form abelian
categories, being equivalent to finite modules over noetherian complete rings, and restriction
between affine opens is exact; kernels therefore glue along the affine opens of `X`. -/
noncomputable instance coherentFormalModuleAbelian [IsLocallyNoetherian X] :
    Abelian (CoherentFormalModule (X.formalCompletion I)) :=
  -- `letI` keeps the abelian structures on the members visible, so that they are seen to extend
  -- the preadditive structure of coherent formal modules.
  letI (U : X.affineOpens) : Abelian (CoherentFormalModule ((directedAffineCover X I).X U)) :=
    have : IsAffine (U : X.Opens) := U.property
    inferInstanceAs (Abelian (CoherentFormalModule
      ((U : X.Opens).toScheme.formalCompletion (I.comap U.val.ι))))
  have hexact (U V : X.affineOpens) (h : U ≤ V) : PreservesLimitsOfShape WalkingParallelPair
      (CoherentFormalModule.pullback ((directedAffineCover X I).trans h)) := by
    have : IsAffine (U : X.Opens) := U.property
    have : IsAffine (V : X.Opens) := V.property
    have := preservesFiniteLimits_pullback_map_of_eq (X.homOfLE h) (I.comap V.val.ι)
      (I.comap U.val.ι) (by rw [← comap_comp, X.homOfLE_ι])
    rw [directedAffineCover_trans]
    exact this.preservesFiniteLimits WalkingParallelPair
  -- The index type of the cover is `X.affineOpens` only up to unfolding, which instance search
  -- does not perform, so the instances on the members are supplied explicitly.
  @CoherentFormalModule.abelianOfDirectedOpenCover _ (directedAffineCover X I)
    (fun U : X.affineOpens ↦ inferInstance) hexact
    (fun (U : X.affineOpens) _ _ _ ↦ inferInstance)

end AlgebraicGeometry.Scheme.formalCompletion
