/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules after extension of scalars

The homology of a complex `M₁ --f--> M₂ --g--> M₃` of `R`-modules at `M₂` is written
`(ker g).map (range f).mkQ`: the image of the cycles `ker g` in the cokernel `M₂ ⧸ range f`.
For an `R`-algebra `S` there is a canonical `S`-linear base change map

`S ⊗[R] H(M₁ → M₂ → M₃) → H(S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃)`,

sending `s ⊗ [m]` to `[s ⊗ m]` (`LinearMap.homologyBaseChange`). It is defined through the
identification `LinearMap.cokernelBaseChangeEquiv` of `S ⊗[R] (M₂ ⧸ range f)` with the cokernel
of `f.baseChange S`. In general it is neither injective nor surjective. This file proves that it
is surjective when the cokernel `M₃ ⧸ range g` is flat, injective when the image `range g` is
flat, and hence bijective for every `S` when `M₃` and `M₃ ⧸ range g` are both flat.

When the homology of `M₁ → M₂ → M₃` computes the cohomology `Hⁱ(X, F)` of a family `X → Spec R`
and its base changes, these maps are the base change maps `R' ⊗ Hⁱ(X, F) → Hⁱ(X_{R'}, F_{R'})` of
cohomology and base change.

## Main declarations

* `LinearMap.homologyBaseChange`: the base change map on homology.
* `LinearMap.homologyBaseChange_surjective_iff`: surjectivity is equivalent to injectivity
  of the base-changed inclusion of the outgoing image.
* `LinearMap.homologyBaseChange_injective_iff`: injectivity is equivalent to injectivity
  of the base-changed inclusion of homology into the incoming cokernel.
* `LinearMap.homologyBaseChange_surjective`: it is surjective when `M₃ ⧸ range g` is flat.
* `LinearMap.homologyBaseChange_injective`: it is injective when `range g` is flat.
* `LinearMap.homologyBaseChange_bijective`: it is bijective when `M₃` and `M₃ ⧸ range g` are flat.
* `LinearMap.homologyBaseChange_bijective_of_flat`: it is bijective when `S` is flat over `R`.
* `LinearMap.quotientRangeToRange`, `LinearMap.exact_subtype_quotientRangeToRange`: the short
  exact sequence `0 → H → M₂ ⧸ range f → range g → 0` presenting homology.
* `LinearMap.injective_baseChange_liftQ_iff`: the homology of the base-changed complex vanishes
  exactly when the base change of the map `M₂ ⧸ range f → M₃` induced by `g` is injective.
* `LinearMap.exact_lTensor_baseChange_iff`: exactness after tensoring with an `S`-module is the
  same for a complex and for its base change to `S`.
* `LinearMap.flat_homology`, `LinearMap.finite_homology`, `LinearMap.finitePresentation_homology`:
  flatness and finiteness of homology, from the short exact sequence
  `0 → H → M₂ ⧸ range f → range g → 0`.

## References

* D. Mumford, *Abelian Varieties*, §5.
* R. Hartshorne, *Algebraic Geometry*, §III.12.
-/

public section

open TensorProduct

namespace LinearMap

variable {R : Type*} (S : Type*) {M₁ M₂ M₃ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)

/-- The base change map on homology: for a complex `M₁ --f--> M₂ --g--> M₃` and an `R`-algebra
`S`, the `S`-linear map `S ⊗[R] H(M₁ → M₂ → M₃) → H(S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃)` sending
`s ⊗ [m]` to `[s ⊗ m]`. Homology is the image of the cycles in the cokernel of the incoming map. -/
noncomputable def homologyBaseChange :
    S ⊗[R] (ker g).map (range f).mkQ →ₗ[S]
      (ker (g.baseChange S)).map (range (f.baseChange S)).mkQ :=
  codRestrict _ (f.cokernelBaseChangeEquiv.toLinearMap ∘ₗ
      ((ker g).map (range f).mkQ).subtype.baseChange S) fun x ↦ by
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul s x =>
      obtain ⟨_, ⟨m, hm, rfl⟩⟩ := x
      exact ⟨s ⊗ₜ m, by simp_all, by simp⟩

/-- The base change map on homology sends `s ⊗ x` to the image of `s ⊗ x` under the
identification of `S ⊗[R] (M₂ ⧸ range f)` with the cokernel of `f.baseChange S`. -/
@[simp]
theorem coe_homologyBaseChange_tmul (s : S) (x : (ker g).map (range f).mkQ) :
    (homologyBaseChange S f g (s ⊗ₜ x) : (S ⊗[R] M₂) ⧸ range (f.baseChange S)) =
      f.cokernelBaseChangeEquiv (s ⊗ₜ (x : M₂ ⧸ range f)) :=
  (rfl)

/-- The base change map on homology, followed by the inclusion into the cokernel of
`f.baseChange S`, is the base change of the inclusion of homology into `M₂ ⧸ range f`, followed
by `cokernelBaseChangeEquiv`. -/
theorem subtype_comp_homologyBaseChange :
    ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ).subtype ∘ₗ
        homologyBaseChange S f g =
      f.cokernelBaseChangeEquiv.toLinearMap ∘ₗ
        ((ker g).map (range f).mkQ).subtype.baseChange S :=
  (rfl)

variable {f g}

/-- The surjection `M₂ ⧸ range f → range g` induced by `g`. Its kernel is the homology
(`LinearMap.ker_quotientRangeToRange`), so homology sits in a short exact sequence
`0 → H → M₂ ⧸ range f → range g → 0` (`LinearMap.exact_subtype_quotientRangeToRange`). -/
noncomputable def quotientRangeToRange (hfg : g ∘ₗ f = 0) : M₂ ⧸ range f →ₗ[R] range g :=
  (range f).liftQ g.rangeRestrict (by rw [ker_rangeRestrict]; exact range_le_ker_iff.2 hfg)

/-- The map `M₂ ⧸ range f → range g` induced by `g` sends the class of `m` to `g m`. -/
@[simp]
theorem coe_quotientRangeToRange_mk (hfg : g ∘ₗ f = 0) (m : M₂) :
    (quotientRangeToRange hfg (Submodule.Quotient.mk m) : M₃) = g m :=
  (rfl)

/-- The map `M₂ ⧸ range f → range g` induced by `g` is surjective. -/
theorem quotientRangeToRange_surjective (hfg : g ∘ₗ f = 0) :
    Function.Surjective (quotientRangeToRange hfg) := by
  rintro ⟨_, ⟨m, rfl⟩⟩
  exact ⟨Submodule.Quotient.mk m, Subtype.ext (coe_quotientRangeToRange_mk hfg m)⟩

/-- The kernel of the map `M₂ ⧸ range f → range g` induced by `g` is the homology
`(ker g).map (range f).mkQ`. -/
theorem ker_quotientRangeToRange (hfg : g ∘ₗ f = 0) :
    ker (quotientRangeToRange hfg) = (ker g).map (range f).mkQ := by
  rw [quotientRangeToRange, Submodule.ker_liftQ, ker_rangeRestrict]

/-- Homology sits in a short exact sequence `0 → H → M₂ ⧸ range f → range g → 0`: the inclusion
of homology into `M₂ ⧸ range f` is exact at `M₂ ⧸ range f` with the map induced by `g`. -/
theorem exact_subtype_quotientRangeToRange (hfg : g ∘ₗ f = 0) :
    Function.Exact ((ker g).map (range f).mkQ).subtype (quotientRangeToRange hfg) := by
  rw [exact_iff, Submodule.range_subtype, ker_quotientRangeToRange]

/-- For a complex `M₁ → M₂ → M₃`, the map `M₂ ⧸ range f → M₃` induced by `g` stays injective after
base change to `S` exactly when the homology of the base-changed complex vanishes. This is the case
`P = S` of `LinearMap.exact_lTensor_iff_injective_lTensor_liftQ`. -/
theorem injective_baseChange_liftQ_iff (hfg : g ∘ₗ f = 0) :
    Function.Injective (((range f).liftQ g (range_le_ker_iff.2 hfg)).baseChange S) ↔
      Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  have hle : range (f.baseChange S) ≤ ker (g.baseChange S) :=
    range_le_ker_iff.2 (by rw [← baseChange_comp, hfg, baseChange_zero])
  refine (exact_lTensor_iff_injective_lTensor_liftQ S (range_le_ker_iff.2 hfg)).symm.trans <|
    (exact_iff (f := f.baseChange S) (g := g.baseChange S)).trans ?_
  rw [Submodule.subsingleton_iff_eq_bot, ← le_ker_iff_map, Submodule.ker_mkQ]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h hle⟩

/-- Homology is flat when the cokernel of the incoming map and the image of the outgoing map are
flat. -/
theorem flat_homology [Module.Flat R (M₂ ⧸ range f)] [Module.Flat R (range g)]
    (hfg : g ∘ₗ f = 0) : Module.Flat R ((ker g).map (range f).mkQ) :=
  (exact_subtype_quotientRangeToRange hfg).flat_left_of_injective_of_surjective
    (Submodule.injective_subtype _) (quotientRangeToRange_surjective hfg)

/-- Homology is finite when the cokernel of the incoming map is finite and the image of the
outgoing map is finitely presented. -/
theorem finite_homology [Module.Finite R (M₂ ⧸ range f)]
    [Module.FinitePresentation R (range g)] (hfg : g ∘ₗ f = 0) :
    Module.Finite R ((ker g).map (range f).mkQ) := by
  have hfg' := Module.FinitePresentation.fg_ker _ (quotientRangeToRange_surjective hfg)
  rw [(exact_subtype_quotientRangeToRange hfg).linearMap_ker_eq, Submodule.range_subtype]
    at hfg'
  exact Module.Finite.iff_fg.2 hfg'

/-- Homology is finitely presented when the cokernel of the incoming map is finitely presented and
the image of the outgoing map is projective. -/
theorem finitePresentation_homology [Module.FinitePresentation R (M₂ ⧸ range f)]
    [Module.Projective R (range g)] (hfg : g ∘ₗ f = 0) :
    Module.FinitePresentation R ((ker g).map (range f).mkQ) :=
  Module.finitePresentation_of_projective_of_exact _ _ (Submodule.injective_subtype _)
    (quotientRangeToRange_surjective hfg) (exact_subtype_quotientRangeToRange hfg)

/-- The homology base change map is surjective exactly when extension of scalars preserves
injectivity of the inclusion of the outgoing image into the next term. -/
theorem homologyBaseChange_surjective_iff (hfg : g ∘ₗ f = 0) :
    Function.Surjective (homologyBaseChange S f g) ↔
      Function.Injective ((range g).subtype.lTensor S) := by
  let ψ := (range f).liftQ g (range_le_ker_iff.2 hfg)
  let e := f.cokernelBaseChangeEquiv (S := S)
  have hzero : g.baseChange S ∘ₗ f.baseChange S = 0 := by
    rw [← baseChange_comp, hfg, baseChange_zero]
  let hle := range_le_ker_iff.2 hzero
  have hcomp : ψ.baseChange S ∘ₗ e.symm.toLinearMap =
      (range (f.baseChange S)).liftQ (g.baseChange S) hle := by
    refine Submodule.linearMap_qext _ ?_
    rw [Submodule.liftQ_mkQ, comp_assoc]
    exact liftQ_baseChange_comp_cokernelBaseChangeEquiv_symm hfg
  let e₀ := LinearEquiv.ofEq _ _ (Submodule.ker_liftQ (range f) g (range_le_ker_iff.2 hfg))
  have he : (ker (TensorProduct.AlgebraTensorModule.lTensor S S ψ)).map e.toLinearMap =
      (ker (g.baseChange S)).map (range (f.baseChange S)).mkQ := by
    rw [TensorProduct.AlgebraTensorModule.lTensor_eq_baseChange, Submodule.map_equiv_eq_comap_symm,
      ← ker_comp, hcomp, Submodule.ker_liftQ]
  let e₁ := e.ofSubmodules _ _ he
  -- The cokernel equivalence identifies the two comparisons on classes of cycles.
  have hmap : e₁.toLinearMap ∘ₗ ψ.tensorKer S S =
      homologyBaseChange S f g ∘ₗ (LinearEquiv.baseChange R S _ _ e₀).toLinearMap := by
    refine AlgebraTensorModule.ext fun s x ↦ ?_
    apply Subtype.ext
    simp [comp_apply, e₁, e₀, e]
  have hψ := surjective_tensorKer_iff S S ψ
  rw [Submodule.range_liftQ] at hψ
  rw [← hψ]
  have h : e₁ ∘ ψ.tensorKer S S = homologyBaseChange S f g ∘ LinearEquiv.baseChange R S _ _ e₀ :=
    funext (DFunLike.congr_fun hmap)
  rw [← EquivLike.surjective_comp (LinearEquiv.baseChange R S _ _ e₀) (homologyBaseChange S f g),
    ← h]
  exact EquivLike.comp_surjective _ e₁

/-- **The base change map on homology is surjective when the outgoing cokernel is flat.** For a
complex `M₁ → M₂ → M₃` with `M₃ ⧸ range g` flat, every homology class of
`S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃` comes from `S ⊗[R] H(M₁ → M₂ → M₃)`, for every `S`. -/
theorem homologyBaseChange_surjective [Module.Flat R (M₃ ⧸ range g)] (hfg : g ∘ₗ f = 0) :
    Function.Surjective (homologyBaseChange S f g) :=
  (homologyBaseChange_surjective_iff S hfg).2
    (lTensor_injective_of_exact_of_flat _ (range g).mkQ_surjective _
      (range g).injective_subtype (exact_subtype_mkQ _) S)

/-- The homology base change map is injective exactly when extension of scalars preserves
injectivity of the inclusion of homology into the incoming cokernel. -/
theorem homologyBaseChange_injective_iff :
    Function.Injective (homologyBaseChange S f g) ↔
      Function.Injective (((ker g).map (range f).mkQ).subtype.lTensor S) := by
  let e := f.cokernelBaseChangeEquiv (S := S)
  have h : Subtype.val ∘ homologyBaseChange S f g =
      e ∘ ((ker g).map (range f).mkQ).subtype.lTensor S :=
    funext (DFunLike.congr_fun (subtype_comp_homologyBaseChange S f g))
  rw [← Function.Injective.of_comp_iff Subtype.val_injective, h, EquivLike.comp_injective]

/-- **The base change map on homology is injective when the image of the outgoing map is
flat.** For a complex `M₁ → M₂ → M₃` with `range g` flat, the map
`S ⊗[R] H(M₁ → M₂ → M₃) → H(S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃)` is injective for every `S`. -/
theorem homologyBaseChange_injective [Module.Flat R (range g)] (hfg : g ∘ₗ f = 0) :
    Function.Injective (homologyBaseChange S f g) :=
  (homologyBaseChange_injective_iff S).2 <|
    lTensor_injective_of_exact_of_flat _ (quotientRangeToRange_surjective hfg) _
      (Submodule.injective_subtype _) (exact_subtype_quotientRangeToRange hfg) S

/-- **Homology commutes with every base change when the outgoing terms are flat.** For a complex
`M₁ → M₂ → M₃` with `M₃` and `M₃ ⧸ range g` flat, the base change map
`S ⊗[R] H(M₁ → M₂ → M₃) → H(S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃)` is bijective for every
`R`-algebra `S`. -/
theorem homologyBaseChange_bijective [Module.Flat R M₃] [Module.Flat R (M₃ ⧸ range g)]
    (hfg : g ∘ₗ f = 0) : Function.Bijective (homologyBaseChange S f g) := by
  have := (range g).flat_of_flat_quotient
  exact ⟨homologyBaseChange_injective S hfg, homologyBaseChange_surjective S hfg⟩

/-- **Homology commutes with flat base change.** For a flat `R`-algebra `S`, the base change map
`S ⊗[R] H(M₁ → M₂ → M₃) → H(S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃)` is bijective, whatever the
modules. The maps need not compose to zero. -/
theorem homologyBaseChange_bijective_of_flat [Module.Flat R S] :
    Function.Bijective (homologyBaseChange S f g) := by
  refine ⟨(homologyBaseChange_injective_iff S).2
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)), ?_⟩
  -- Flat base change carries the cycles `ker g` onto the cycles of the base-changed maps.
  rintro ⟨_, m, hm, rfl⟩
  rw [ker_baseChange_of_flat] at hm
  obtain ⟨t, rfl⟩ := hm
  refine ⟨((range f).mkQ.submoduleMap (ker g)).baseChange S t, Subtype.ext ?_⟩
  have key : ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ).subtype ∘ₗ
      homologyBaseChange S f g ∘ₗ ((range f).mkQ.submoduleMap (ker g)).baseChange S =
      (range (f.baseChange S)).mkQ ∘ₗ (ker g).subtype.baseChange S := by
    ext; simp
  exact DFunLike.congr_fun key t

omit [CommRing S] [Algebra R S] in
/-- **Exactness after successive base changes.** Extending the scalars of `M₁ --f--> M₂ --g--> M₃`
to an `R`-algebra `A` does not change exactness after tensoring with an `A`-module `B`. -/
theorem exact_lTensor_baseChange_iff (A B : Type*) [CommRing A] [Algebra R A] [AddCommGroup B]
    [Module A B] [Module R B] [IsScalarTower R A B] :
    Function.Exact ((f.baseChange A).lTensor B) ((g.baseChange A).lTensor B) ↔
      Function.Exact (f.lTensor B) (g.lTensor B) :=
  (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := AlgebraTensorModule.cancelBaseChange R A A B M₁)
    (e₂ := AlgebraTensorModule.cancelBaseChange R A A B M₂)
    (e₃ := AlgebraTensorModule.cancelBaseChange R A A B M₃)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A g)).symm

end LinearMap
