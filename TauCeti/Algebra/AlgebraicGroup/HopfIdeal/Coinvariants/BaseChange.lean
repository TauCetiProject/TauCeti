/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import Mathlib.RingTheory.RingHomProperties
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange
import TauCeti.RingTheory.TensorProduct.Descent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Flat base change of coinvariant algebras

For a closed subgroup `N` of an affine group `G`, the algebra of functions invariant under
right translation by `N` commutes with flat extension of scalars. No normality, finite-type,
or smoothness assumption is needed. This compares the candidate coordinate algebra of `G/N`
with the corresponding candidate after extending the ground field.

Two consequences describe the inclusion `O(G)^N ↪ O(G)` after extension of scalars. A property
of this inclusion that is stable under base change, such as faithful flatness or finite
presentation, passes to the inclusion of the invariants of the scalar-extended subgroup
(`TauCeti.CommHopfAlgCat.property_val_coinvariants_baseChangeHopfIdeal`). If `N` is the fibre
of `G → Spec O(G)^N` over the identity coset, then so is its scalar extension
(`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_toIdeal_eq_span_coinvariants_counit_eq_zero`); this
needs no flatness. If `O(G)` is flat modulo the invariants of `N`, then the same holds after
a flat extension of scalars
(`TauCeti.CommHopfAlgCat.flat_quotient_coinvariants_baseChangeHopfIdeal`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3.
* Mathlib's `AlgHom.tensorEqualizerEquiv`.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {H : _root_.CommHopfAlgCat.{v} R}

noncomputable section

/-- Compare the targets of the original and base-changed coinvariance equations. -/
private def coinvariantsTensorComparison (I : HopfIdeal R H) :
    (S ⊗[R] H) ⊗[S] ((S ⊗[R] H) ⧸ (baseChangeHopfIdeal (K := S) I).toIdeal) ≃ₐ[S]
      S ⊗[R] (H ⊗[R] (H ⧸ I.toIdeal)) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : (S ⊗[R] H) ≃ₐ[S] (S ⊗[R] H))
    (_root_.CommHopfAlgCat.ofIso (quotientBaseChangeIso (K := S) I)).toAlgEquiv).trans
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S H (H ⧸ I.toIdeal)).symm

private theorem coinvariantsTensorComparison_tmul_mk (I : HopfIdeal R H)
    (s t : S) (x y : H) :
    coinvariantsTensorComparison I
        ((s ⊗ₜ[R] x) ⊗ₜ[S] Ideal.Quotient.mk (baseChangeHopfIdeal (K := S) I).toIdeal
          (t ⊗ₜ[R] y)) =
      (s * t) ⊗ₜ[R] (x ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal y) := by
  simp only [coinvariantsTensorComparison, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, BialgEquiv.coe_toAlgEquiv]
  rw [_root_.CommHopfAlgCat.ofIso_apply (quotientBaseChangeIso (K := S) I),
    quotientBaseChangeIso_hom_hom_mk_tmul]
  exact TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul R S H
    (H ⧸ I.toIdeal) s t x (Ideal.Quotient.mk I.toIdeal y)

/-- Transport the base-changed coaction across the quotient and tensor comparisons. -/
private theorem coinvariantsTensorComparison_map_comul (I : HopfIdeal R H) (z : S ⊗[R] H) :
    coinvariantsTensorComparison I
        (Algebra.TensorProduct.map (AlgHom.id S (S ⊗[R] H))
          (Ideal.Quotient.mkₐ S (baseChangeHopfIdeal (K := S) I).toIdeal)
          (Coalgebra.comul (R := S) z)) =
      Algebra.TensorProduct.map (AlgHom.id S S)
        ((Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)).comp
          (Bialgebra.comulAlgHom R H)) z := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s h =>
    simp only [TauCeti.Coalgebra.baseChange_comul_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact (coinvariantsTensorComparison_tmul_mk I s 1 x y).trans (by rw [mul_one])

private theorem coinvariantsTensorComparison_tmul_one (I : HopfIdeal R H) (z : S ⊗[R] H) :
    coinvariantsTensorComparison I
        (z ⊗ₜ[S] (1 : (S ⊗[R] H) ⧸ (baseChangeHopfIdeal (K := S) I).toIdeal)) =
      Algebra.TensorProduct.map (AlgHom.id S S)
        (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] (H ⧸ I.toIdeal)) z := by
  induction z with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul s h =>
    have he := coinvariantsTensorComparison_tmul_mk I s 1 h 1
    simpa only [← Algebra.TensorProduct.one_def, map_one, mul_one,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply] using he

/-- The base-changed coinvariance equation is the scalar extension of the original equalizer. -/
private theorem coinvariants_baseChange_eq_equalizer (I : HopfIdeal R H) :
    (baseChangeHopfIdeal (K := S) I).coinvariants =
      AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id S S)
          ((Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)).comp
            (Bialgebra.comulAlgHom R H)))
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] (H ⧸ I.toIdeal))) := by
  ext z
  rw [HopfIdeal.mem_coinvariants_iff, AlgHom.mem_equalizer,
    ← (coinvariantsTensorComparison (S := S) I).injective.eq_iff,
    coinvariantsTensorComparison_map_comul, coinvariantsTensorComparison_tmul_one]

/-- Flat scalar extension commutes with taking functions invariant under a closed subgroup:
`S ⊗[R] H^{co H/I} ≃ (S ⊗[R] H)^{co (S ⊗[R] H)/I_S}`. -/
def coinvariantsBaseChangeEquiv [Module.Flat R S] (I : HopfIdeal R H) :
    S ⊗[R] I.coinvariants ≃ₐ[S] (baseChangeHopfIdeal (K := S) I).coinvariants :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (Subalgebra.equivOfEq _ _ (HopfIdeal.coinvariants_eq_equalizer I))).trans <|
  (AlgHom.tensorEqualizerEquiv S S
    ((Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)).comp
      (Bialgebra.comulAlgHom R H)) Algebra.TensorProduct.includeLeft).trans
    (Subalgebra.equivOfEq _ _ (coinvariants_baseChange_eq_equalizer I).symm)

/-- The comparison sends a tensor of invariant functions to the same tensor in the ambient
coordinate algebra. -/
@[simp]
theorem coe_coinvariantsBaseChangeEquiv [Module.Flat R S] (I : HopfIdeal R H)
    (z : S ⊗[R] I.coinvariants) :
    (coinvariantsBaseChangeEquiv I z : S ⊗[R] H) =
      Algebra.TensorProduct.map (AlgHom.id S S) I.coinvariants.val z := by
  induction z with
  | add x y hx hy => simpa only [map_add, Subalgebra.coe_add] using congrArg₂ (· + ·) hx hy
  | tmul s h =>
    simp [coinvariantsBaseChangeEquiv, Subalgebra.equivOfEq_apply,
      AlgHom.tensorEqualizerEquiv_apply, AlgHom.coe_tensorEqualizer]

/-- Including the inverse image of an invariant function recovers that function in the
ambient scalar-extended coordinate algebra. -/
@[simp]
theorem map_coinvariantsBaseChangeEquiv_symm [Module.Flat R S] (I : HopfIdeal R H)
    (z : (baseChangeHopfIdeal (K := S) I).coinvariants) :
    Algebra.TensorProduct.map (AlgHom.id S S) I.coinvariants.val
        ((coinvariantsBaseChangeEquiv I).symm z) = (z : S ⊗[R] H) := by
  rw [← coe_coinvariantsBaseChangeEquiv I, AlgEquiv.apply_symm_apply]

/-- As subalgebras of the scalar-extended coordinate ring, coinvariants commute with flat
base change. -/
@[simp]
theorem coinvariants_baseChangeHopfIdeal [Module.Flat R S] (I : HopfIdeal R H) :
    (baseChangeHopfIdeal (K := S) I).coinvariants = I.coinvariants.baseChange S := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := (coinvariantsBaseChangeEquiv (S := S) I).surjective ⟨z, hz⟩
    exact ⟨x, (coe_coinvariantsBaseChangeEquiv I x).symm.trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x, rfl⟩
    exact (coe_coinvariantsBaseChangeEquiv I x) ▸ (coinvariantsBaseChangeEquiv I x).property

/-- If the functions on `G` modulo those invariant under `N` are flat over the base, then so are the
functions on `G_S` modulo those invariant under `N_S`, for a flat extension of scalars `R → S`. -/
instance flat_quotient_coinvariants_baseChangeHopfIdeal [Module.Flat R S] (I : HopfIdeal R H)
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] :
    Module.Flat S (baseChange (K := S) H ⧸
      Subalgebra.toSubmodule (baseChangeHopfIdeal (K := S) I).coinvariants) := by
  refine .of_linearEquiv ((Subalgebra.toSubmodule I.coinvariants).baseChangeQuotientEquiv
    (.refl S (S ⊗[R] H)) ?_).symm
  rw [coinvariants_baseChangeHopfIdeal, Subalgebra.toSubmodule_baseChange]
  simp

/-- A scalar multiple of an invariant function is invariant after extension of scalars. No
flatness is needed for this inclusion. -/
theorem tmul_mem_coinvariants_baseChangeHopfIdeal (I : HopfIdeal R H) (s : S) {h : H}
    (hh : h ∈ I.coinvariants) :
    s ⊗ₜ[R] h ∈ (baseChangeHopfIdeal (K := S) I).coinvariants := by
  rw [coinvariants_baseChange_eq_equalizer, AlgHom.mem_equalizer]
  simpa using congrArg (s ⊗ₜ[R] ·) (HopfIdeal.mem_coinvariants_iff.mp hh)

/-- If a closed subgroup is cut out by its invariant functions vanishing at the identity, then so
is its scalar extension: the fibre of `G → Spec O(G)^N` over the identity coset commutes with
extension of scalars. -/
theorem baseChangeHopfIdeal_toIdeal_eq_span_coinvariants_counit_eq_zero (I : HopfIdeal R H)
    (hI : I.toIdeal = Ideal.span {h | h ∈ I.coinvariants ∧ Coalgebra.counit (R := R) h = 0}) :
    (baseChangeHopfIdeal (K := S) I).toIdeal =
      Ideal.span {z | z ∈ (baseChangeHopfIdeal (K := S) I).coinvariants ∧
        Coalgebra.counit (R := S) z = 0} := by
  refine le_antisymm ?_ (HopfIdeal.span_coinvariants_counit_eq_zero_le _)
  rw [baseChangeHopfIdeal_toIdeal, hI, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨h, ⟨hh, h0⟩, rfl⟩
  exact Ideal.subset_span ⟨tmul_mem_coinvariants_baseChangeHopfIdeal I 1 hh, by simp [h0]⟩

end

section Property

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  {H : _root_.CommHopfAlgCat.{u} R}

/-- A property of ring maps that respects isomorphisms and is stable under base change passes
from the inclusion of the invariant functions to the inclusion of the invariant functions after a
flat extension of scalars. -/
theorem property_val_coinvariants_baseChangeHopfIdeal
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hiso : RingHom.RespectsIso P) (hbase : RingHom.IsStableUnderBaseChange P)
    (I : HopfIdeal R H) (h : P I.coinvariants.val.toRingHom) :
    P (baseChangeHopfIdeal (K := S) I).coinvariants.val.toRingHom := by
  have he : (baseChangeHopfIdeal (K := S) I).coinvariants.val.toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id R S) I.coinvariants.val).toRingHom.comp
        (coinvariantsBaseChangeEquiv (S := S) I).symm.toRingEquiv.toRingHom :=
    RingHom.ext fun z ↦ (map_coinvariantsBaseChangeEquiv_symm I z).symm
  rw [he]
  exact hiso.2 _ _ (hbase.tensorProduct_map I.coinvariants.val h)

end Property

end TauCeti.CommHopfAlgCat
