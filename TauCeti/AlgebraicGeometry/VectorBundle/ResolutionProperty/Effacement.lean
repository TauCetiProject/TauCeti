/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Efface
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
public import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Ext

/-!
# Vector bundles efface Ext on a scheme with the resolution property

Let `X` be a quasi-compact scheme with affine diagonal. Every quasi-coherent sheaf `F` embeds into
a quasi-coherent sheaf `J`, the direct sum of the direct images of the restrictions of `F` to a
finite affine open cover, such that `Extⁿ⁺¹(V, J) = 0` for every finite locally free sheaf `V`.

If `X` is quasi-separated with the resolution property, its diagonal is affine, and it follows by
dimension shifting that every class in `Extⁿ⁺¹(V, F)`, for `V` finite locally free and `F`
quasi-coherent, pulls back to zero along an epimorphism onto `V` from a finite locally free sheaf.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_mono_isQuasicoherent_subsingleton_ext`: the embedding.
* `AlgebraicGeometry.Scheme.HasResolutionProperty.effacesExt`: the effacement property.

## References

* [The Stacks Project, Tag 0F8E](https://stacks.math.columbia.edu/tag/0F8E).
-/

public section

open CategoryTheory Limits Abelian TauCeti.AlgebraicGeometry

universe w u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [CompactSpace X] [HasExt.{w} X.Modules]

/-- On a quasi-compact scheme with affine diagonal, every quasi-coherent sheaf `F` embeds into a
quasi-coherent sheaf `J` such that `Extⁿ⁺¹(V, J) = 0` for every finite locally free sheaf `V`. -/
theorem Modules.exists_mono_isQuasicoherent_subsingleton_ext
    [IsAffineHom (pullback.diagonal (terminal.from X))] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ (J : X.Modules) (i : F ⟶ J), J.IsQuasicoherent ∧ Mono i ∧
      ∀ V, Modules.isFiniteLocallyFree X V → ∀ n, Subsingleton (Ext.{w} V J (n + 1)) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : X.Opens := (𝒰.f i).opensRange
  have hU (i : 𝒰.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (𝒰.f i)
  have (i : 𝒰.I₀) : IsAffineHom (U i).ι := (hU i).isAffineHom_ι
  have (i : 𝒰.I₀) : IsAffine (U i).toScheme := hU i
  have (i : 𝒰.I₀) := Modules.isQuasicoherent_restrictFunctor (U i).ι F
  let G (i : 𝒰.I₀) : X.Modules :=
    (Modules.pushforward (U i).ι).obj ((Modules.restrictFunctor (U i).ι).obj F)
  have hG (i : 𝒰.I₀) : (G i).IsQuasicoherent := inferInstance
  refine ⟨⨁ G, _, isQuasicoherent_of_isColimit (K := Discrete.functor G) (fun j ↦ hG j.as)
    (biproduct.isColimit G),
    Modules.mono_biproduct_lift_restrictAdjunction_unit U 𝒰.iSup_opensRange F, fun V hV n ↦ ?_⟩
  obtain ⟨_, _⟩ := V.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 hV
  have (i : 𝒰.I₀) : Subsingleton (Ext.{w} V (G i) (n + 1)) :=
    Modules.subsingleton_ext_pushforward_succ_of_isAffine V (U i).ι _ n
  have := Fintype.ofFinite 𝒰.I₀
  exact (Ext.addEquivBiproduct V (biproduct.isBilimit G) (n + 1)).toEquiv.subsingleton

/-- **Vector bundles efface Ext.** On a quasi-compact quasi-separated scheme with the resolution
property, every class of positive degree in `Ext(V, F)`, for `V` finite locally free and `F`
quasi-coherent, pulls back to zero along an epimorphism from a finite locally free sheaf. -/
theorem HasResolutionProperty.effacesExt [QuasiSeparatedSpace X] [X.HasResolutionProperty] :
    (Modules.isFiniteLocallyFree X).EffacesExt (Modules.isQuasicoherent X) := by
  refine ObjectProperty.effacesExt_of_exists_mono (fun F (_ : F.IsQuasicoherent) ↦ ?_)
    fun J Q q _ (_ : J.IsQuasicoherent) (_ : Q.IsQuasicoherent) V hV g ↦ ?_
  · obtain ⟨J, i, hJ, hi, hExt⟩ := Modules.exists_mono_isQuasicoherent_subsingleton_ext F
    exact ⟨J, i, hi, hJ, Modules.isQuasicoherent_cokernel i, hExt⟩
  · have : V.IsQuasicoherent := V.isQuasicoherent_of_isFiniteLocallyFree hV
    have := (V.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 hV).2
    obtain ⟨E, r, hE, _⟩ := HasResolutionProperty.exists_epi_comp (pullback.snd q g)
    exact ⟨E, r ≫ pullback.snd q g, r ≫ pullback.fst q g, hE, inferInstance, by
      rw [Category.assoc, pullback.condition, Category.assoc]⟩

end AlgebraicGeometry.Scheme
