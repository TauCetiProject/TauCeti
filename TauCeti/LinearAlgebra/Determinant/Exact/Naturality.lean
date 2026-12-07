/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Exact

/-!
# Splittings and naturality of the determinant line of a short exact sequence

For a short exact sequence `0 → U → V → W → 0` of finite-dimensional vector spaces, with maps
`f : U → V` and `g : V → W`, the isomorphism `det U ⊗ det W ≃ det V`
(`TauCeti.detLineShortExactEquiv`) is the exterior product after any splitting: for every linear
section `s` of `g`, the image of `a ⊗ w` in the exterior algebra of `V` is the product of the image
of `a` along `f` with the image of `w` along `s`
(`TauCeti.coe_detLineShortExactEquiv_tmul_eq_map_mul_map`). The product does not depend on `s`,
since two sections differ by a map into `f U`, whose top exterior power is already a factor. Along
a lift `l` of an automorphism `e` of `W` instead of a section, the product is `det e` times the
isomorphism (`TauCeti.map_mul_map_eq_det_smul_coe_detLineShortExactEquiv`); for instance, a lift
whose composite with `g` is block triangular with identity diagonal blocks gives the isomorphism
itself.

Consequently the isomorphism is natural for isomorphisms of short exact sequences
(`TauCeti.detLineCongr_detLineShortExactEquiv`): if `eU`, `eV` and `eW` are isomorphisms
intertwining two short exact sequences, then `det eV` carries the isomorphism of the first sequence
to that of the second, after `det eU ⊗ det eW`. For instance, the exchange of factors of a fibre
product intertwines the two short exact sequences cutting the fibre products out of `X × Y` and
`Y × X` with the negation of the base (`TauCeti.LinearAlgebra.Determinant.FiberProduct`).

## Main results

* `TauCeti.coe_detLineShortExactEquiv_tmul_eq_map_mul_map`: the isomorphism is the exterior product
  along `f` and any section of `g`.
* `TauCeti.map_mul_map_eq_det_smul_coe_detLineShortExactEquiv`: along a lift of an automorphism `e`
  of the quotient instead of a section, the exterior product is `det e` times the isomorphism.
* `TauCeti.detLineCongr_detLineShortExactEquiv`: its naturality for isomorphisms of short exact
  sequences.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} (hf : Function.Injective f) (hfg : Function.Exact f g)
  (hg : Function.Surjective g)

/-- **`TauCeti.detLineShortExactEquiv` is the exterior product after a splitting.** For any linear
section `s` of `g`, the image of `a ⊗ w` in the exterior algebra of `V` is the product of the
images of `a` along `f` and of `w` along `s`. -/
theorem coe_detLineShortExactEquiv_tmul_eq_map_mul_map {s : W →ₗ[K] V}
    (hs : g ∘ₗ s = LinearMap.id) (a : detLine K U) (w : detLine K W) :
    (detLineShortExactEquiv hf hfg hg (a ⊗ₜ w) : ExteriorAlgebra K V) =
      ExteriorAlgebra.map f (a : ExteriorAlgebra K U) *
        ExteriorAlgebra.map s (w : ExteriorAlgebra K W) := by
  obtain ⟨r, rfl⟩ := (Module.finBasis K W).exists_smul_ιMulti_eq w
  have hb : g ∘ (s ∘ Module.finBasis K W) = Module.finBasis K W :=
    funext fun i ↦ LinearMap.congr_fun hs (Module.finBasis K W i)
  have key := coe_detLineShortExactEquiv_tmul_eq_map_mul hf hfg hg a (s ∘ Module.finBasis K W)
  rw [hb] at key
  rw [TensorProduct.tmul_smul, map_smul, Submodule.coe_smul, key, Submodule.coe_smul, map_smul,
    mul_smul_comm, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]

/-- **Lifting an automorphism of the quotient.** If `l : W → V` lifts an automorphism `e` of `W`
along `g`, that is `g ∘ l = e`, then the product of the images of `a` along `f` and of `w` along
`l` is `det e` times the image of `a ⊗ w` under `TauCeti.detLineShortExactEquiv`. For `e` the
identity this is `TauCeti.coe_detLineShortExactEquiv_tmul_eq_map_mul_map`. -/
theorem map_mul_map_eq_det_smul_coe_detLineShortExactEquiv {l : W →ₗ[K] V} (e : W ≃ₗ[K] W)
    (he : g ∘ₗ l = e.toLinearMap) (a : detLine K U) (w : detLine K W) :
    ExteriorAlgebra.map f (a : ExteriorAlgebra K U) *
        ExteriorAlgebra.map l (w : ExteriorAlgebra K W) =
      LinearMap.det (e : W →ₗ[K] W) •
        (detLineShortExactEquiv hf hfg hg (a ⊗ₜ w) : ExteriorAlgebra K V) := by
  -- `l ∘ e⁻¹` is a section of `g`, and `l = (l ∘ e⁻¹) ∘ e`.
  have hs : g ∘ₗ (l ∘ₗ e.symm.toLinearMap) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, he, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap]
  have hl : ExteriorAlgebra.map l (w : ExteriorAlgebra K W) =
      ExteriorAlgebra.map (l ∘ₗ e.symm.toLinearMap)
        ((e.detLineCongr w : detLine K W) : ExteriorAlgebra K W) := by
    rw [LinearEquiv.coe_detLineCongr, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      LinearMap.comp_assoc, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  rw [hl, LinearEquiv.detLineCongr_apply_eq_det_smul, Submodule.coe_smul, map_smul,
    mul_smul_comm, coe_detLineShortExactEquiv_tmul_eq_map_mul_map hf hfg hg hs]

variable {U' V' W' : Type*} [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
  [AddCommGroup W'] [Module K W'] [FiniteDimensional K U'] [FiniteDimensional K W']
  {f' : U' →ₗ[K] V'} {g' : V' →ₗ[K] W'} (hf' : Function.Injective f') (hfg' : Function.Exact f' g')
  (hg' : Function.Surjective g')

/-- **Naturality of `TauCeti.detLineShortExactEquiv`.** For isomorphisms `eU`, `eV` and `eW`
intertwining the short exact sequences `0 → U → V → W → 0` and `0 → U' → V' → W' → 0`, the
isomorphism `det V ≃ det V'` induced by `eV` takes the isomorphism of the first sequence to that of
the second, after `det eU ⊗ det eW`. -/
theorem detLineCongr_detLineShortExactEquiv (eU : U ≃ₗ[K] U') (eV : V ≃ₗ[K] V')
    (eW : W ≃ₗ[K] W') (hfe : f' ∘ₗ eU.toLinearMap = eV.toLinearMap ∘ₗ f)
    (hge : g' ∘ₗ eV.toLinearMap = eW.toLinearMap ∘ₗ g) (t : detLine K U ⊗[K] detLine K W) :
    eV.detLineCongr (detLineShortExactEquiv hf hfg hg t) =
      detLineShortExactEquiv hf' hfg' hg'
        (TensorProduct.congr eU.detLineCongr eW.detLineCongr t) := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  -- The section `eV ∘ s ∘ eW⁻¹` of `g'` is carried by `eV` from the section `s` of `g`.
  have hs' : g' ∘ₗ (eV.toLinearMap ∘ₗ s ∘ₗ eW.symm.toLinearMap) = LinearMap.id := by
    ext x
    have h₁ := LinearMap.congr_fun hge (s (eW.symm x))
    have h₂ := LinearMap.congr_fun hs (eW.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a w =>
    have hs'' : (eV.toLinearMap ∘ₗ s ∘ₗ eW.symm.toLinearMap) ∘ₗ eW.toLinearMap =
        eV.toLinearMap ∘ₗ s := by
      ext; simp
    refine Subtype.ext ?_
    rw [LinearEquiv.coe_detLineCongr, coe_detLineShortExactEquiv_tmul_eq_map_mul_map hf hfg hg hs,
      congr_tmul, coe_detLineShortExactEquiv_tmul_eq_map_mul_map hf' hfg' hg' hs',
      LinearEquiv.coe_detLineCongr, LinearEquiv.coe_detLineCongr, map_mul]
    simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hfe, hs'']

end TauCeti
