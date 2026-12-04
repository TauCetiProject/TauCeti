/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Extensionality for morphisms to polynomial projective space

On a standard affine chart, the coordinate ratios generate the chart ring over the coefficient
ring. Consequently, a morphism to polynomial projective space over the coefficient ring is
determined by the pullbacks of the coordinate ratios on a cover.

The chart argument adapts [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/Basic.lean`.
-/

public section

open CategoryTheory HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {R I : Type u} [CommRing R] {X : Scheme.{u}}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "D[" i "]" => Proj.basicOpen 𝒜 (MvPolynomial.X i)
local notation "B[" i "]" => Away 𝒜 (MvPolynomial.X i)

/-- Two morphisms to polynomial projective space agree if they agree over the coefficient ring
and on every coordinate ratio on a cover by opens mapping into the corresponding standard
charts. -/
theorem eq_of_appLE_awayXRatio (f g : X ⟶ Proj 𝒜)
    (hbase : f ≫ Proj.toSpecCoeff 𝒜 = g ≫ Proj.toSpecCoeff 𝒜)
    (V : I → X.Opens) (hV : ⨆ i, V i = ⊤)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ D[i]) (hg : ∀ i, V i ≤ g ⁻¹ᵁ D[i])
    (h : ∀ i j, f.appLE D[i] (V i) (hf i)
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      g.appLE D[i] (V i) (hg i)
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j))) :
    f = g := by
  refine (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hV)).hom_ext f g fun index ↦ ?_
  let i : I := index
  let a := Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos
  let r (k : X ⟶ Proj 𝒜) (hk : V i ≤ k ⁻¹ᵁ D[i]) : (.of B[i]) ⟶ Γ(X, V i) :=
    Proj.awayToSection 𝒜 (MvPolynomial.X i) ≫ k.appLE D[i] (V i) hk
  have hr (k : X ⟶ Proj 𝒜) (hk : V i ≤ k ⁻¹ᵁ D[i]) :
      (V i).toSpecΓ ≫ Spec.map (r k hk) ≫ a = (V i).ι ≫ k := by
    simp only [r, a]
    rw [Spec.map_comp, ← Category.assoc (V i).toSpecΓ,
      Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← Proj.basicOpenToSpec,
      ← Proj.basicOpenIsoSpec_hom 𝒜 _ (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos,
      Proj.awayι, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
  let c : CommRingCat.of R ⟶ .of B[i] := CommRingCat.ofHom (algebraMap R B[i])
  have ha : a ≫ Proj.toSpecCoeff 𝒜 = Spec.map c :=
    Proj.awayι_toSpecCoeff 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos
  have hc : c ≫ r f (hf i) = c ≫ r g (hg i) := by
    have hover : (V i).toSpecΓ ≫ Spec.map (c ≫ r f (hf i)) =
        (V i).toSpecΓ ≫ Spec.map (c ≫ r g (hg i)) := by
      simp only [Spec.map_comp, ← ha, reassoc_of% (hr f (hf i)), reassoc_of% (hr g (hg i)), hbase]
    apply (cancel_mono (V i).topIso.inv).mp
    have hc' := congrArg (fun k : (V i).toScheme ⟶ Spec (.of R) ↦
      (Scheme.ΓSpecIso (.of R)).inv ≫ k.appTop) hover
    simpa only [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc, Category.assoc] using hc'
  let : Algebra R Γ(X, V i) := ((r f (hf i)).hom.comp (algebraMap R B[i])).toAlgebra
  let f' : B[i] →ₐ[R] Γ(X, V i) :=
    { (r f (hf i)).hom with commutes' := fun _ ↦ rfl }
  let g' : B[i] →ₐ[R] Γ(X, V i) :=
    { (r g (hg i)).hom with commutes' := fun x ↦
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) x).symm }
  have he : f' = g' := AlgHom.ext_of_adjoin_eq_top
    (TauCeti.MvPolynomial.adjoin_range_awayXRatio i) (Set.eqOn_range.mpr (funext (h i)))
  have he' : r f (hf i) = r g (hg i) :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom he)
  exact (hr f (hf i)).symm.trans (he' ▸ hr g (hg i))

end AlgebraicGeometry.Scheme.Hom
