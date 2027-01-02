/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
public import TauCeti.Algebra.Colimit.Ring.Iterate
import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
import TauCeti.Algebra.Category.FrobeniusModuleCat.FreeCover
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
import TauCeti.Algebra.Colimit.Module.Semilinear
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Bending
import TauCeti.CategoryTheory.Retract.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Frobenius modules depend only on the colimit along the Frobenius

Let `f : S → S'` intertwine ring endomorphisms `σ` of `S` and `τ` of `S'`. Suppose that `f` induces
an isomorphism between the colimits `S → S → ⋯` and `S' → S' → ⋯` along `σ` and `τ`
(`RingHom.IterateColimit.map`). In other words, every element of `S'` is carried into the image of
`f` by a power of `τ`, and two elements of `S` with the same image under `f` are identified by a
power of `σ`. Then scalar extension along `f` is an equivalence between the finite projective
linearized Frobenius modules over `(S, σ)` and over `(S', τ)`. It is braided monoidal, and it
preserves and reflects short exact sequences. Neither endomorphism has to be injective or flat.

The idea is that an isomorphism `σ^* M ≅ M` lets one replace each vector and each matrix by its
Frobenius transforms, and these descend from `S'` to `S`:

* every `x` in `S' ⊗ M` has an iterate `Fⁿ x` of the form `1 ⊗ m`, and if `1 ⊗ m = 0`, then
  `Fⁿ m = 0` for some `n`. So `m ↦ 1 ⊗ m` is a bijection on the vectors fixed by
  the Frobenius. These are the morphisms from the unit object, and finite projective Frobenius
  modules have duals, so scalar extension is fully faithful;
* a system matrix `A` over `S'` is isomorphic to its transforms `τⁿ(A)`, one of which descends to
  `S`. So every finite free Frobenius module descends, and every finite projective one is a retract
  of a finite free one.

For `f` a localization-type inclusion such as the one of a ring of functions on a small disc into
the union of all such rings, this is the principle that a Frobenius module spreads out to every
radius.

## Main results

* `TauCeti.FrobeniusModuleCat.exists_iterate_frobenius_eq_oneTmul`,
  `TauCeti.FrobeniusModuleCat.exists_iterate_frobenius_eq_zero`: descent of vectors.
* `TauCeti.FrobeniusModuleCat.bijOn_oneTmul_fixedPoints`: the vectors of `M` and of `S' ⊗ M` fixed
  by the Frobenius agree.
* `TauCeti.FrobeniusModuleCat.extendScalars_map_tensorUnit_bijective`: scalar extension along `f`
  is bijective on morphisms from the unit object to any Frobenius module.
* `TauCeti.FrobeniusModuleCat.exists_extendScalars_iso_of_free`: every finite free Frobenius module
  over `(S', τ)` descends to a finite free one.
* `TauCeti.FrobeniusModuleCat.isEquivalence_extendScalarsFiniteProjective_of_bijective`: scalar
  extension along `f` is an equivalence on finite projective Frobenius modules.
* `TauCeti.FrobeniusModuleCat.extendScalars_map_hom_f_surjective_iff`,
  `TauCeti.FrobeniusModuleCat.shortExact_map_extendScalarsFiniteProjective_map_ι_forget_iff`:
  it preserves and reflects surjections and short exact sequences.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.5.2 for the reduction to finite free modules, and §6.3 for the equivalences between
  Frobenius modules over different period rings.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Function Module Matrix

universe u

namespace TauCeti.FrobeniusModuleCat

open ModuleCat.ExtendScalars (oneTmul)

variable {S S' : Type u} [CommRing S] [CommRing S'] {σ : S →+* S} {τ : S' →+* S'}
  {f : S →+* S'} (h : f.comp σ = τ.comp f)

/-! ### Descent of vectors -/

/-- If every element of `S'` is carried into the image of `f` by a power of `τ`, then every vector
of `S' ⊗ M` is carried to a vector of the form `1 ⊗ m` by a power of the Frobenius. -/
theorem exists_iterate_frobenius_eq_oneTmul
    (hf : Surjective (RingHom.IterateColimit.map σ τ f (RingHom.congr_fun h)))
    (M : FrobeniusModuleCat σ) (x : ((extendScalars f h).obj M).carrier) :
    ∃ (n : ℕ) (m : M.carrier),
      ((extendScalars f h).obj M).frobenius^[n] x = oneTmul f M.carrier m := by
  have hx : x ∈ (⊤ : Submodule S' ((extendScalars f h).obj M).carrier) := Submodule.mem_top
  -- The carrier of the scalar extension is the scalar extension of the carrier, by definition.
  rw [show (⊤ : Submodule S' ((extendScalars f h).obj M).carrier) =
    Submodule.span S' (Set.range (oneTmul f M.carrier)) from
      (ModuleCat.ExtendScalars.span_range_oneTmul f M.carrier).symm] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨0, m, rfl⟩
  | zero => exact ⟨0, 0, (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, m, hm⟩ := hx
    obtain ⟨k, l, hl⟩ := hy
    refine ⟨n + k, M.frobenius^[k] m + M.frobenius^[n] l, ?_⟩
    have hx := iterate_add_apply ((extendScalars f h).obj M).frobenius k n x
    have hy := iterate_add_apply ((extendScalars f h).obj M).frobenius n k y
    rw [hm, extendScalars_frobenius_iterate_oneTmul] at hx
    rw [hl, extendScalars_frobenius_iterate_oneTmul] at hy
    rw [map_add, ← hx, ← hy, add_comm k n]
    exact iterate_map_add _ _ _ _
  | smul s x _ hx =>
    obtain ⟨n, m, hm⟩ := hx
    obtain ⟨k, t, ht⟩ := (RingHom.IterateColimit.map_surjective_iff f _).1 hf s
    refine ⟨n + k, σ^[n] t • M.frobenius^[k] m, ?_⟩
    have hx := iterate_add_apply ((extendScalars f h).obj M).frobenius k n x
    rw [hm, extendScalars_frobenius_iterate_oneTmul, add_comm] at hx
    have hs : f (σ^[n] t) = τ^[n + k] s := by
      rw [(show Semiconj f σ τ from RingHom.congr_fun h).iterate_right n t, ← ht, iterate_add_apply]
    rw [map_smulₛₗ, ← hx, hs]
    exact iterate_map_smulₛₗ _ _ _ _

variable (hf : Bijective (RingHom.IterateColimit.map σ τ f (RingHom.congr_fun h)))

include hf

/-- If `f` induces an isomorphism of colimits along `σ` and `τ`, then every vector `m` of `M` with
`1 ⊗ m = 0` in `S' ⊗ M` is killed by a power of the Frobenius. -/
theorem exists_iterate_frobenius_eq_zero (M : FrobeniusModuleCat σ) {m : M.carrier}
    (hm : oneTmul f M.carrier m = 0) : ∃ n : ℕ, M.frobenius^[n] m = 0 := by
  let := f.toAlgebra
  -- `algebraMap S S'` is `f` and the scalar extension along `f` is `S' ⊗[S] M`, by definition.
  exact Semiconj.exists_iterate_eq_zero_of_one_tmul_eq_zero (S := S')
    (RingHom.congr_fun h) hf M.frobenius
      ((ModuleCat.ExtendScalars.oneTmul_apply f M.carrier m).symm.trans hm)

/-- **Scalar extension does not change the vectors fixed by the Frobenius**: if `f` induces an
isomorphism of colimits along `σ` and `τ`, then `m ↦ 1 ⊗ m` is a bijection from the fixed vectors of
`M` to those of `S' ⊗ M`. -/
theorem bijOn_oneTmul_fixedPoints (M : FrobeniusModuleCat σ) :
    Set.BijOn (oneTmul f M.carrier) (fixedPoints M.frobenius)
      (fixedPoints ((extendScalars f h).obj M).frobenius) :=
  Semiconj.bijOn_fixedPoints (F := M.frobenius) (F' := ((extendScalars f h).obj M).frobenius)
    (J := oneTmul f M.carrier)
    (fun m ↦ (extendScalars_frobenius_oneTmul f h M m).symm)
    (fun _ hm ↦ exists_iterate_frobenius_eq_zero h hf M hm)
    (exists_iterate_frobenius_eq_oneTmul h hf.surjective M)

/-! ### The equivalence of categories -/

/-- **Scalar extension is bijective on morphisms from the unit object** to an arbitrary linearized
Frobenius module, if `f` induces an isomorphism of colimits along `σ` and `τ`. -/
theorem extendScalars_map_tensorUnit_bijective (M : FrobeniusModuleCat σ) :
    Bijective ((extendScalars f h).map : (𝟙_ (FrobeniusModuleCat σ) ⟶ M) → _) := by
  let e := (extendScalarsεIso f h).symm.homFromEquiv (Z := (extendScalars f h).obj M) |>.trans
    (tensorUnitHomEquiv ((extendScalars f h).obj M))
  have hb := bijOn_oneTmul_fixedPoints h hf M
  have he : e ∘ (extendScalars f h).map = hb.mapsTo.restrict ∘ tensorUnitHomEquiv M := by
    funext g
    refine Subtype.ext ((coe_tensorUnitHomEquiv _ _).trans ?_)
    -- Both sides are `1 ⊗ g 1`, the value of the scalar extension of `g` at `1 ⊗ 1`. By definition,
    -- `e` precomposes with the unit comparison and evaluates at `1 : S'`, where the carrier of the
    -- unit is `S'`. Since this carrier is `S'` only after unfolding, the steps are chained with
    -- `Eq.trans` instead of `rw`.
    refine (congrArg _ (extendScalarsεIso_hom_hom_f_apply f h (1 : S'))).trans ?_
    refine (extendScalars_map_hom_f_tmul f h g 1 (1 : S)).trans ?_
    exact (ModuleCat.ExtendScalars.oneTmul_apply f M.carrier _).symm.trans
      (congrArg _ (coe_tensorUnitHomEquiv M g).symm)
  rw [← Equiv.comp_bijective _ e, he]
  exact hb.bijective.comp (tensorUnitHomEquiv M).bijective

private theorem extendScalarsFiniteProjective_map_bijective
    (M N : (isFiniteProjective σ).FullSubcategory) :
    Bijective ((extendScalarsFiniteProjective f h).map : (M ⟶ N) → _) := by
  have hunit (P : (isFiniteProjective σ).FullSubcategory) :
      Bijective ((extendScalarsFiniteProjective f h).map : (𝟙_ _ ⟶ P) → _) := by
    -- On underlying morphisms, the restricted functor is scalar extension. The unit of the full
    -- subcategory is the unit of the whole category by definition.
    have hι : (isFiniteProjective τ).fullyFaithfulι.homEquiv ∘
          (extendScalarsFiniteProjective f h).map =
        (extendScalars f h).map ∘ (isFiniteProjective σ).fullyFaithfulι.homEquiv :=
      funext fun g : 𝟙_ _ ⟶ P ↦ extendScalarsFiniteProjective_map_hom f h g
    rw [← Equiv.comp_bijective _ (isFiniteProjective τ).fullyFaithfulι.homEquiv, hι]
    exact (extendScalars_map_tensorUnit_bijective h hf P.obj).comp
      (isFiniteProjective σ).fullyFaithfulι.homEquiv.bijective
  let F := extendScalarsFiniteProjective f h
  exact ⟨(F.map_injective_iff_tensorUnit (ᘁM) M N).2 (hunit _).injective,
    (F.map_surjective_iff_tensorUnit (ᘁM) M N).2 (hunit _).surjective⟩

/-- **Descent of finite free Frobenius modules.** If `f` induces an isomorphism of colimits along
`σ` and `τ`, then every finite free Frobenius module over `(S', τ)` is the scalar extension of a
finite free Frobenius module over `(S, σ)`. -/
theorem exists_extendScalars_iso_of_free (P : FrobeniusModuleCat τ)
    [Module.Free S' P.carrier] [Module.Finite S' P.carrier] :
    ∃ M : FrobeniusModuleCat σ, Module.Free S M.carrier ∧ Module.Finite S M.carrier ∧
      Nonempty ((extendScalars f h).obj M ≅ P) := by
  obtain ⟨⟨k, A⟩, ⟨eP⟩⟩ := (MatrixDifferenceSystem.essImage_realization_iff P).2
    ⟨inferInstance, inferInstance⟩
  -- A transform `τⁿ(A)` of the system matrix, which defines an isomorphic module, descends to `S`.
  obtain ⟨n, B, hB⟩ := RingHom.IterateColimit.exists_units_map_eq_iterate
    (fun X : Matrix (Fin k) (Fin k) S ↦ Matrix.ext fun i j ↦ RingHom.congr_fun h (X i j))
    ⟨RingHom.IterateColimit.map_mapMatrix_injective _ hf.injective,
      RingHom.IterateColimit.map_mapMatrix_surjective _ hf.surjective⟩ A
  obtain ⟨e⟩ := MatrixDifferenceSystem.nonempty_iso_map_iterate (σ := τ) ⟨k, A⟩ n
  rw [← hB, ← GeneralLinearGroup.map_eq_unitsMap] at e
  let M := (MatrixDifferenceSystem.realization σ).obj ⟨k, B⟩
  obtain ⟨hfin, hfree⟩ := (MatrixDifferenceSystem.essImage_realization_iff M).1
    ((MatrixDifferenceSystem.realization σ).obj_mem_essImage _)
  have e₁ : (extendScalars f h).obj M ≅
      (MatrixDifferenceSystem.realization τ).obj ⟨k, GeneralLinearGroup.map f B⟩ :=
    let d := Pi.basisFun S (Fin k)
    let d' := Pi.basisFun S' (Fin k)
    -- By definition, `(realization _).obj X` is `X.toFrobeniusModule` (`realization_obj`).
    extendScalarsIsoOfSystemMatrixEq (M := M) d f h d' <|
      (congrArg (GeneralLinearGroup.map f)
        (MatrixDifferenceSystem.systemMatrix_toFrobeniusModule ⟨k, B⟩)).trans
          (MatrixDifferenceSystem.systemMatrix_toFrobeniusModule
            ⟨k, GeneralLinearGroup.map f B⟩).symm
  have e₂ := (MatrixDifferenceSystem.realization τ).mapIso e.symm
  exact ⟨M, hfree, hfin, ⟨e₁ ≪≫ e₂ ≪≫ eP⟩⟩

/-- **Frobenius modules depend only on the colimit along the Frobenius.** If `f : S → S'` induces an
isomorphism between the colimits of `S` along `σ` and of `S'` along `τ`, then scalar extension along
`f` is an equivalence between the finite projective linearized Frobenius modules over `(S, σ)` and
over `(S', τ)`. This functor is braided monoidal. -/
theorem isEquivalence_extendScalarsFiniteProjective_of_bijective :
    (extendScalarsFiniteProjective f h).IsEquivalence := by
  have : (extendScalarsFiniteProjective f h).Faithful :=
    ⟨fun {M N} ↦ (extendScalarsFiniteProjective_map_bijective h hf M N).injective⟩
  have : (extendScalarsFiniteProjective f h).Full :=
    ⟨fun {M N} ↦ (extendScalarsFiniteProjective_map_bijective h hf M N).surjective⟩
  refine { essSurj := ⟨fun N ↦ ?_⟩ }
  have := (isFiniteProjective_iff.mp N.property).1
  have := (isFiniteProjective_iff.mp N.property).2
  obtain ⟨P, hfree, hfin, ⟨r⟩⟩ := exists_finite_free_retract N.obj
  obtain ⟨M, hM, hM', ⟨e⟩⟩ := exists_extendScalars_iso_of_free h hf P
  have hP : isFiniteProjective τ P := isFiniteProjective_iff.2 ⟨hfin, inferInstance⟩
  let r' : Retract N ⟨P, hP⟩ := (isFiniteProjective τ).fullyFaithfulι.preimageRetract r
  exact (extendScalarsFiniteProjective f h).essImage.prop_of_retract r'
      ⟨⟨M, isFiniteProjective_iff.2 ⟨hM', inferInstance⟩⟩, ⟨(isFiniteProjective τ).isoMk e⟩⟩

/-! ### Exactness -/

/-- If `f` induces an isomorphism of colimits along `σ` and `τ`, a morphism to a finitely
generated Frobenius module is surjective if and only if its scalar extension along `f` is. -/
theorem extendScalars_map_hom_f_surjective_iff {M N : FrobeniusModuleCat σ}
    [Module.Finite S N.carrier] (g : M ⟶ N) :
    Surjective ((extendScalars f h).map g).hom.f ↔ Surjective g.hom.f := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hR (n : ℕ) (x : M.carrier) : g.hom.f (M.frobenius^[n] x) = N.frobenius^[n] (g.hom.f x) :=
      (show Semiconj g.hom.f M.frobenius N.frobenius from map_frobenius g).iterate_right n x
    -- Every vector of `N` has an iterate in the image of `g`.
    have hN (y : N.carrier) : ∃ n x, g.hom.f x = N.frobenius^[n] y := by
      obtain ⟨x, hx⟩ := hg (oneTmul f N.carrier y)
      obtain ⟨n, m, hm⟩ := exists_iterate_frobenius_eq_oneTmul h hf.surjective M x
      have hgm : oneTmul f N.carrier (g.hom.f m) = oneTmul f N.carrier (N.frobenius^[n] y) := by
        rw [← ModuleCat.ExtendScalars.map_oneTmul, ← extendScalars_frobenius_iterate_oneTmul f h,
          ← hx, ← hm, ← extendScalars_map_hom_f f h]
        exact (show Semiconj _ _ _ from map_frobenius ((extendScalars f h).map g)).iterate_right n x
      obtain ⟨k, hk⟩ := exists_iterate_frobenius_eq_zero h hf N
        ((map_sub _ _ _).trans (sub_eq_zero.2 hgm))
      rw [iterate_map_sub, sub_eq_zero, ← iterate_add_apply, ← hR] at hk
      exact ⟨k + n, _, hk⟩
    choose n x hx using hN
    -- So a common iterate of a finite set of generators, which generates `N`, is in the image.
    obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule S N.carrier).FG)
    refine (LinearMap.range_eq_top (f := g.hom.f.hom)).1 (eq_top_iff.2 ?_)
    rw [← N.span_image_frobenius_iterate ht (t.sup n), Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := n) hy)
    rw [hk, iterate_add_apply, ← hx]
    exact ⟨_, hR k _⟩
  · have := (ModuleCat.epi_iff_surjective g.hom.f).2 hg
    have := (ModuleCat.extendScalars f).preservesEpimorphisms_of_adjunction
      (ModuleCat.extendRestrictScalarsAdj f)
    rw [extendScalars_map_hom_f]
    exact (ModuleCat.epi_iff_surjective ((ModuleCat.extendScalars f).map g.hom.f)).1 inferInstance

/-- **The equivalence `isEquivalence_extendScalarsFiniteProjective_of_bijective` is exact in both
directions**: a sequence of finite projective Frobenius modules over `(S, σ)` is short exact, on
underlying modules, if and only if its scalar extension along `f` is. If scalar extension along `σ`
and `τ` is exact, these sequences are the conflations of `finiteProjectiveExactStructure`. -/
theorem shortExact_map_extendScalarsFiniteProjective_map_ι_forget_iff
    (T : ShortComplex (isFiniteProjective σ).FullSubcategory) :
    ((T.map (extendScalarsFiniteProjective f h)).map
      ((isFiniteProjective τ).ι ⋙ forget τ)).ShortExact ↔
        (T.map ((isFiniteProjective σ).ι ⋙ forget σ)).ShortExact := by
  refine ⟨fun hT ↦ ?_, shortExact_map_extendScalarsFiniteProjective_map_ι_forget f h⟩
  have := isEquivalence_extendScalarsFiniteProjective_of_bijective h hf
  have := (isFiniteProjective_iff.mp T.X₂.property).1
  have := (isFiniteProjective_iff.mp T.X₂.property).2
  have := (isFiniteProjective_iff.mp T.X₃.property).1
  have := (isFiniteProjective_iff.mp T.X₃.property).2
  -- The last map of the complex in `hT` is the scalar extension of `T.g` on underlying modules, by
  -- definition of the restricted functor.
  have hg : Surjective T.g.hom.hom.f :=
    (extendScalars_map_hom_f_surjective_iff h hf T.g.hom).1
      ((ModuleCat.epi_iff_surjective _).1 hT.epi_g)
  -- Compare `T` with the short exact sequence defined by the kernel `K` of `T.g`.
  obtain ⟨K, i, w, hK, hK', ⟨s⟩⟩ := exists_finite_projective_kernel_of_surjective T.g.hom hg
  let T' : ShortComplex (isFiniteProjective σ).FullSubcategory :=
    .mk (X₁ := ⟨K, isFiniteProjective_iff.2 ⟨hK, hK'⟩⟩) (ObjectProperty.homMk i) T.g
      (ObjectProperty.hom_ext _ (hom_ext w))
  -- The maps of underlying modules of `T'` are those of `i` and `T.g`, by definition.
  have hT' : (T'.map ((isFiniteProjective σ).ι ⋙ forget σ)).ShortExact := s.shortExact
  -- Both first terms are kernels of `T.g`, since the forgetful functors reflect kernels.
  have k : IsLimit (KernelFork.ofι T.f T.zero) :=
    isLimitOfReflects (extendScalarsFiniteProjective f h ⋙ (isFiniteProjective τ).ι ⋙ forget τ)
      ((KernelFork.isLimitMapConeEquiv _ _).symm hT.fIsKernel)
  have k' : IsLimit (KernelFork.ofι T'.f T'.zero) :=
    isLimitOfReflects ((isFiniteProjective σ).ι ⋙ forget σ)
      ((KernelFork.isLimitMapConeEquiv _ _).symm hT'.fIsKernel)
  let e : T ≅ T' := ShortComplex.isoMk (k.conePointUniqueUpToIso k') (Iso.refl _) (Iso.refl _)
    ((k.conePointUniqueUpToIso_hom_comp k' .zero).trans (Category.comp_id _).symm) (by simp [T'])
  exact (ShortComplex.shortExact_iff_of_iso
    (((isFiniteProjective σ).ι ⋙ forget σ).mapShortComplex.mapIso e)).2 hT'

end TauCeti.FrobeniusModuleCat
