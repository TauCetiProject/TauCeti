/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AlgebraicCocycle
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# The kernel of the Newton map

Let `1 → Lˣ → E → Gal(L/k) → 1` be an extension of groups and let `G` be an affine group over `k`.
A 1-cocycle `x` of `Gal(L/k)` in `G(L)` gives the algebraic 1-cocycle `(1, x)` of `E`, with the
trivial cocharacter. This embeds `H¹(Gal(L/k), G(L))` in `H¹_alg(E, G(L))`, and the image is the
kernel of the Newton map.

For the Weil group of `ℝ` this is the embedding of `H¹(ℝ, G)` in Kottwitz's set `B(ℝ, G)`.

## Main definitions

* `TauCeti.AlgebraicCocycle.ofGalois`: the algebraic 1-cocycle `(1, x)`.
* `TauCeti.AlgebraicH1.ofGalois`: the induced map on classes.

## Main results

* `TauCeti.AlgebraicH1.ofGalois_injective`: the map on classes is injective.
* `TauCeti.AlgebraicH1.range_ofGalois`: its image is the kernel of the Newton map.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2 and §10.2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints Cocharacter CocharacterClass

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {E : Type*} [Group E]
  {H : _root_.CommHopfAlgCat.{u} k} (S : GroupExtension Lˣ E (L ≃ₐ[k] L))

namespace AlgebraicCocycle

/-- The algebraic 1-cocycle `(1, x)` of a 1-cocycle `x` of `Gal(L/k)` in `G(L)`, as a map that is
equivariant for the change of basis by `G(L)`. -/
noncomputable def ofGalois :
    CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))
      →[GaloisPoints k H L] AlgebraicCocycle S H where
  toFun x :=
    { cocharacter := _root_.CommHopfAlgCat.ofHom ((_root_.Bialgebra.unitBialgHom L _).comp
        (_root_.Bialgebra.counitBialgHom L (baseChange (K := L) H)))
      cocycle := x.comap S.rightHom
      baseChangeEquiv_cocycle_inl z := by
        rw [CrossedCocycle.comap_apply, S.rightHom_inl, x.apply_one, map_one, pointsHom_apply,
          _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
      conjIso_cocycle_comp w := by
        rw [scalarConjCocharacter_unit_comp_counit, conjIso_def,
          ← _root_.CommHopfAlgCat.smul_hom_def]
        exact _root_.CommHopfAlgCat.smul_hom_unit_comp_counit (H := baseChange (K := L) H)
          (L := _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) _ }
  map_smul' g x := by
    refine ext ?_ (CrossedCocycle.comap_smul x S.rightHom g)
    rw [smul_cocharacter, conjIso_def, ← _root_.CommHopfAlgCat.smul_hom_def]
    exact (_root_.CommHopfAlgCat.smul_hom_unit_comp_counit (H := baseChange (K := L) H)
      (L := _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) _).symm

variable {S}

@[simp]
theorem ofGalois_cocharacter
    (x : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    (ofGalois S x).cocharacter =
      _root_.CommHopfAlgCat.ofHom ((_root_.Bialgebra.unitBialgHom L _).comp
        (_root_.Bialgebra.counitBialgHom L (baseChange (K := L) H))) :=
  (rfl)

@[simp]
theorem ofGalois_cocycle
    (x : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    (ofGalois S x).cocycle = x.comap S.rightHom :=
  (rfl)

theorem ofGalois_injective : Function.Injective (ofGalois S (H := H)) := fun _ _ h ↦
  CrossedCocycle.comap_injective S.rightHom_surjective (congrArg cocycle h)

/-- An algebraic 1-cocycle comes from a 1-cocycle of `Gal(L/k)` exactly when its cocharacter is
trivial. -/
theorem exists_ofGalois_eq_iff {b : AlgebraicCocycle S H} :
    (∃ x, ofGalois S x = b) ↔
      b.cocharacter = _root_.CommHopfAlgCat.ofHom ((_root_.Bialgebra.unitBialgHom L _).comp
        (_root_.Bialgebra.counitBialgHom L (baseChange (K := L) H))) := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ofGalois_cocharacter x, fun hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := (CrossedCocycle.exists_comap_eq_iff S.rightHom_surjective).mpr
    fun w (hw : w ∈ S.rightHom.ker) ↦ show b.cocycle w = 1 by
      rw [← S.range_inl_eq_ker_rightHom] at hw
      obtain ⟨z, rfl⟩ := hw
      apply (baseChangeEquiv k L H).injective
      rw [b.baseChangeEquiv_cocycle_inl, hb, pointsHom_apply, _root_.CommHopfAlgCat.hom_ofHom,
        BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, map_one]
  exact ⟨x, ext hb.symm hx⟩

end AlgebraicCocycle

namespace AlgebraicH1

/-- The map `H¹(Gal(L/k), G(L)) → H¹_alg(E, G(L))` that sends the class of `x` to the class of
`(1, x)`. -/
noncomputable def ofGalois : CrossedCocycle.GaugeClass
    (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)) → AlgebraicH1 S H :=
  Quotient.lift (fun x ↦ mk (AlgebraicCocycle.ofGalois S x)) fun x y h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    exact (congrArg mk (_root_.map_smul (AlgebraicCocycle.ofGalois S) g y)).trans (mk_smul g _)

variable {S}

@[simp]
theorem ofGalois_mk
    (x : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    ofGalois S (Quotient.mk'' x) = mk (AlgebraicCocycle.ofGalois S x) :=
  (rfl)

/-- **`H¹(Gal(L/k), G(L))` embeds in `H¹_alg(E, G(L))`.** -/
theorem ofGalois_injective : Function.Injective (ofGalois S (H := H)) := by
  intro x y h
  induction x using Quotient.inductionOn with | h x =>
  induction y using Quotient.inductionOn with | h y =>
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.mp ((ofGalois_mk x).symm.trans (h.trans (ofGalois_mk y)))
  rw [← _root_.map_smul] at hg
  refine Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, ?_⟩)
  rw [← AlgebraicCocycle.ofGalois_injective hg]
  exact inv_smul_smul g x

/-- **The kernel of the Newton map** is `H¹(Gal(L/k), G(L))`. -/
theorem range_ofGalois : Set.range (ofGalois S (H := H)) =
    {c : AlgebraicH1 S H | newton c = trivial _} := by
  ext c
  induction c using induction_on with | h b =>
  change mk b ∈ Set.range (ofGalois S) ↔ newton (mk b) = trivial _
  rw [newton_mk, ofHom_eq_trivial_iff, ← AlgebraicCocycle.exists_ofGalois_eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with | h x =>
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.mp ((ofGalois_mk x).symm.trans hx)
    exact ⟨g • x, _root_.map_smul _ g x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Quotient.mk'' x, ofGalois_mk x⟩

@[simp]
theorem newton_ofGalois (x : CrossedCocycle.GaugeClass
    (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L))) :
    newton (ofGalois S x) = trivial _ :=
  range_ofGalois.le ⟨x, rfl⟩

end AlgebraicH1

end TauCeti
