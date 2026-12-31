/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Efface
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
public import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Ext

/-!
# Vector bundles efface Ext on a scheme with the resolution property

Let `X` be a quasi-compact quasi-separated scheme with the resolution property. Its diagonal is
affine, so every quasi-coherent sheaf `F` embeds into a quasi-coherent sheaf `J` such that
`Extⁿ⁺¹(V, J) = 0` for every finite locally free sheaf `V`
(`AlgebraicGeometry.Scheme.Modules.exists_mono_isQuasicoherent_subsingleton_ext`). It follows by
dimension shifting that every class in `Extⁿ⁺¹(V, F)`, for `V` finite locally free and `F`
quasi-coherent, pulls back to zero along an epimorphism onto `V` from a finite locally free sheaf.

## Main result

* `AlgebraicGeometry.Scheme.HasResolutionProperty.effacesExt`: the effacement property.

## References

* [The Stacks Project, Tag 0F8E](https://stacks.math.columbia.edu/tag/0F8E).
-/

public section

open CategoryTheory Limits Abelian TauCeti.AlgebraicGeometry

universe w u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [CompactSpace X] [HasExt.{w} X.Modules]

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
