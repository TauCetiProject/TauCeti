/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
import TauCeti.AlgebraicGeometry.PicardFunctor.FpqcLocalKernel
import TauCeti.AlgebraicGeometry.Sites.Fppf.CoverOfSieve

/-!
# Line bundles and sections of the relative Picard sheaf

Let `f : X ⟶ S` be a morphism of schemes. We compare the relative Picard presheaf
`T ↦ Pic(X_T) / Pic(T)` with its fppf sheafification in both directions.

Every section of the relative Picard sheaf over `T` becomes the class of a line bundle on the
members of an fppf cover of `T`. In the other direction, if `f` preserves global functions after
every base change through `T`, then the presheaf is separated at `T`: a class of line bundles on
`X_T` is determined by the section of the sheaf that it defines. No section of `f` is needed; it
would only be needed for every section of the sheaf to be the class of a line bundle.

## Main results

* `TauCeti.AlgebraicGeometry.exists_fppfCover_relativePicardToFppfSheaf_app_eq_map`: a section of
  the relative Picard sheaf is represented by line bundles on an fppf cover.
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_injective_of_bijective_appTop`: the
  relative Picard presheaf is separated for the fppf topology.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.2.5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S}

/-- Every section of the relative Picard fppf sheaf over `T` is represented by a line bundle over
each member of some fppf cover of `T`. -/
theorem exists_fppfCover_relativePicardToFppfSheaf_app_eq_map
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T.left, ∀ i,
      ∃ a : LineBundleClass (pullback (𝒰.f i ≫ T.hom) f),
        (relativePicardToFppfSheaf f).app (op (Over.mk (𝒰.f i ≫ T.hom)))
            (relativePicardAddPresheafMk f (op (Over.mk (𝒰.f i ≫ T.hom))) a) =
          (relativePicardFppfSheaf f).obj.map
            (Over.homMk (𝒰.f i) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op σ := by
  have h := Presheaf.imageSieve_mem (Scheme.fppfTopology.over S) (relativePicardToFppfSheaf f) σ
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_of_mem_fppfTopology h
  refine ⟨𝒰, fun i ↦ ?_⟩
  have hi := h𝒰 i
  rw [Sieve.overEquiv_iff] at hi
  obtain ⟨b, hb⟩ := hi
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ b
  exact ⟨a, hb⟩

/-- Two line-bundle classes defining the same section of the relative Picard fppf sheaf agree over
the members of an fppf cover, on the nose and not only up to line bundles from the base. -/
private theorem exists_ofArrows_mem_fppfTopology_pullback_eq
    {a b : LineBundleClass (pullback T.hom f)}
    (h : (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a) =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) b)) :
    ∃ (ι : Type u) (U : ι → Over S) (g : ∀ i, U i ⟶ T),
      Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈ Scheme.fppfTopology T.left ∧
        ∀ i, LineBundleClass.pullback ((Over.pullback f).map (g i)).left a =
          LineBundleClass.pullback ((Over.pullback f).map (g i)).left b := by
  have hc := Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f) _ _ h
  rw [GrothendieckTopology.mem_over_iff] at hc
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_of_mem_fppfTopology hc
  -- Near each point of a member of this cover, the two classes agree on the nose.
  have key (t : T.left) : ∃ (V : Over S) (g : V ⟶ T),
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) g.left ∧
      t ∈ Set.range g.left ∧
      LineBundleClass.pullback ((Over.pullback f).map g).left a =
        LineBundleClass.pullback ((Over.pullback f).map g).left b := by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq t
    let U : Over S := Over.mk (𝒰.f i ≫ T.hom)
    let ψ : U ⟶ T := Over.homMk (𝒰.f i)
    have hi := h𝒰 i
    rw [Sieve.overEquiv_iff, Presheaf.equalizerSieve_apply, relativePicardAddPresheaf_map_mk,
      relativePicardAddPresheaf_map_mk, relativePicardAddPresheafMk_eq_iff] at hi
    obtain ⟨V, hyV, hV⟩ := exists_opens_pullback_eq_of_relativePicardPresheaf_map_mk_eq f
      (T := U) (t := y) (U := ⊤) (TopologicalSpace.Opens.mem_top _)
      (congrArg ((relativePicardPresheaf f).map (Over.homMk _).op) hi)
    let j : Over.mk (V.ι ≫ U.hom) ⟶ U := Over.homMk V.ι
    have h𝒰p := 𝒰.map_prop i
    have : Flat (𝒰.f i) := h𝒰p.1
    have : LocallyOfFinitePresentation (𝒰.f i) := h𝒰p.2
    refine ⟨_, j ≫ ψ, ?_, ⟨⟨y, hyV⟩, rfl⟩, ?_⟩
    · rw [Over.comp_left]
      exact ⟨inferInstanceAs (Flat (V.ι ≫ 𝒰.f i)),
        inferInstanceAs (LocallyOfFinitePresentation (V.ι ≫ 𝒰.f i))⟩
    · rw [Functor.map_comp, Over.comp_left, ← LineBundleClass.pullback_comp,
        ← LineBundleClass.pullback_comp]
      exact hV
  choose V g hg ht hab using key
  exact ⟨T.left, V, g, Precoverage.generate_mem_toGrothendieck
    (Scheme.Cover.mkOfCovers T.left (fun t ↦ (V t).left) (fun t ↦ (g t).left)
      (fun t ↦ ⟨t, ht t⟩) hg).mem₀, hab⟩

/-- **The relative Picard presheaf is separated.** If `f` preserves global functions after every
base change through `T`, then the canonical map `Pic(X_T) / Pic(T) ⟶ Pic_{X/S}(T)` to the fppf
sheafification is injective, with no section of `f`. -/
theorem relativePicardToFppfSheaf_app_injective_of_bijective_appTop
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop) :
    Function.Injective ((relativePicardToFppfSheaf f).app (op T)) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ x
  obtain ⟨b, rfl⟩ := relativePicardAddPresheafMk_surjective f _ y
  obtain ⟨ι, U, g, hg, hab⟩ := exists_ofArrows_mem_fppfTopology_pullback_eq f hxy
  obtain ⟨n, hn⟩ := LineBundleClass.exists_eq_mul_pullback_of_fpqc_locally_eq f g hf
    (Scheme.fppfTopology_le_fpqcTopology _ hg) a b hab
  rw [hn, relativePicardAddPresheafMk_mul]
  exact (congrArg _ (relativePicardAddPresheafMk_pullback_fst f (op T) n)).trans (add_zero _)

end TauCeti.AlgebraicGeometry
