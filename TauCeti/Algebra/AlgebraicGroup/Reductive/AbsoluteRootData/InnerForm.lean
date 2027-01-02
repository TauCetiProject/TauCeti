/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Transport
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Inner forms and the Galois action on the based root datum

Let `G` and `G'` be reductive groups over a field `k` of characteristic zero, and let `ψ : G ≃ G'`
be an isomorphism over the algebraic closure. It identifies the based root data of `G` and `G'`, by
the canonical equivalence `TauCeti.AbsoluteRootData.comparison`. This file proves that `ψ` is an
inner twist (`TauCeti.GaloisPoints.IsInnerTwist`) exactly when this equivalence commutes with the
actions of the absolute Galois group. In particular, if `G'` is split, then `G` is an inner form of
`G'` by `ψ` exactly when the Galois group acts trivially on the based root datum of `G`.

Two facts give this.

* The canonical equivalence of `σ(ψ)` is the conjugate by `σ` of that of `ψ`. So `ψ` intertwines the
  actions of `σ` exactly when `σ(ψ)` and `ψ` have the same canonical equivalence.
* Two isomorphisms have the same canonical equivalence only if they differ by an inner automorphism.
  This reduces to an automorphism of `G` which, after composing it with an inner automorphism, is
  the identity on a maximal torus. Such an automorphism is the inner automorphism of a point of the
  torus (`TauCeti.SplitMaximalTorus.fixingAut_le_range_innerAut`).

The first fact holds in every characteristic. It also describes the Galois action on the based root
datum of every form `G'` of `G`: it is the action for `G`, twisted by the image of the cocycle of
`ψ` under the action of the automorphisms of `G` on its based root datum.

As in the other files on absolute root data, `ψ` is given by its coordinate map `e`, from the
coordinate algebra of `G'` to that of `G`.

## Main definitions

* `TauCeti.AbsoluteRootData.autAction`: the action of the automorphisms of `G` over the algebraic
  closure on the based root datum of `G`.

## Main results

* `TauCeti.AbsoluteRootData.ker_autAction`: the kernel of this action is the group of inner
  automorphisms.
* `TauCeti.AbsoluteRootData.comparison_eq_comparison_iff`: two isomorphisms over the algebraic
  closure have the same canonical equivalence exactly when they differ by an inner automorphism.
* `TauCeti.AbsoluteRootData.autCongr_comparison_symm_galoisAction`: the Galois action on the based
  root datum of a form is the twist by its cocycle.
* `TauCeti.AbsoluteRootData.isInnerTwist_iff_autCongr_comparison_comp_galoisAction`: the inner
  twists are the isomorphisms which commute with the Galois actions on the based root data.
* `TauCeti.AbsoluteRootData.isInnerTwist_iff_galoisAction_eq_one`: a form of a split group is an
  inner form exactly when the Galois group acts trivially on its based root datum.

## References

* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), Corollary 2.14 and §3.2.
* B. Conrad, *Reductive Group Schemes* (2014), Proposition 7.1.6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
-/

public section

open CategoryTheory RootPairing TauCeti.GaloisPoints
open TauCeti.CommHopfAlgCat

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')

/-! ### The action of the automorphisms on the based root datum -/

/-- **The action of the automorphisms of `G` over the algebraic closure on the based root datum.**
The automorphism of `G` with coordinate map `a` acts by the canonical equivalence of the absolute
root datum with itself through its inverse. The inverse makes this a homomorphism, because the
coordinate maps reverse the order of composition. -/
noncomputable def autAction :
    Aut (baseChange (K := AlgebraicClosure k) H.obj) →* D.base.basedAut :=
  .mk' (fun a ↦ ⟨D.comparison D a.asIso.symm,
      Base.mem_basedAut_iff_map_eq.mpr (D.map_base_comparison D _)⟩) fun a b ↦ Subtype.ext <| by
    rw [Subgroup.coe_mul, Equiv.mul_eq_comp, comp_comparison, Aut.mul_asIso, Iso.trans_symm]

/-- The action of an automorphism is the canonical equivalence through its inverse. -/
@[simp]
theorem coe_autAction_apply (a : Aut (baseChange (K := AlgebraicClosure k) H.obj)) :
    (D.autAction a : D.rootDatum.Aut) = D.comparison D a.asIso.symm :=
  (rfl)

/-- **Inner automorphisms act trivially on the based root datum.** -/
@[simp]
theorem autAction_innerAut
    (g : WithConv (baseChange (K := AlgebraicClosure k) H.obj →ₐ[AlgebraicClosure k]
      AlgebraicClosure k)) :
    D.autAction ((baseChange (K := AlgebraicClosure k) H.obj).innerAut g) = 1 := by
  obtain ⟨x, hx⟩ := mem_range_innerAut_iff.mp ⟨g, rfl⟩
  refine Subtype.ext ?_
  rw [coe_autAction_apply, hx, ← conjIso_inv, comparison_conjIso, OneMemClass.coe_one,
    Equiv.one_eq_id]

/-- **The action of the automorphisms on the based root datum is equivariant**: the Galois conjugate
`σ(a)` acts as the conjugate of the action of `a` by the action of `σ`. -/
@[simp]
theorem autAction_smul (σ : Field.absoluteGaloisGroup k)
    (a : Aut (baseChange (K := AlgebraicClosure k) H.obj)) :
    D.autAction (Field.absoluteGaloisGroup.toAlgEquiv σ • a) =
      D.basedGaloisAction σ * D.autAction a * (D.basedGaloisAction σ)⁻¹ := by
  refine Subtype.ext ?_
  rw [coe_autAction_apply, AlgEquiv.smul_aut_asIso, ← scalarConjIso_symm, comparison_scalarConjIso]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_basedGaloisAction_apply, coe_autAction_apply,
    Equiv.mul_eq_comp, Equiv.comp_assoc, Equiv.inv_eq_symm]

/-- **The Galois action on the based root datum of a form is twisted by its cocycle.** Let
`ψ : G ≃ G'` be an isomorphism over the algebraic closure, with coordinate map `e`. Identify the
based root data of `G` and `G'` through `ψ`. Then `σ` acts on the one of `G'` as it does on the one
of `G`, followed by the action of the value at `σ` of the cocycle of `ψ`. -/
theorem autCongr_comparison_symm_galoisAction
    (e : baseChange (K := AlgebraicClosure k) H'.obj ≅ baseChange (K := AlgebraicClosure k) H.obj)
    (σ : Field.absoluteGaloisGroup k) :
    (D'.comparison D e.symm).autCongr (D'.galoisAction σ) =
      D.autAction (e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ)) * D.galoisAction σ := by
  have h : (e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ)).asIso.symm =
      e.symm ≪≫ scalarConjIso (Field.absoluteGaloisGroup.toAlgEquiv σ) e := by
    ext1
    rw [Iso.symm_hom, Iso.formCocycle_asIso_inv, Iso.trans_hom, Iso.symm_hom, scalarConjIso_hom]
  rw [coe_autAction_apply, h, ← D.comp_comparison D' D, comparison_scalarConjIso,
    Equiv.autCongr_apply, symm_comparison, Iso.symm_symm_eq, Equiv.mul_eq_comp]
  simp only [Equiv.comp_assoc, RootPairing.Equiv.symm_comp_self, Equiv.id_comp]

/-! ### Isomorphisms with the same canonical equivalence -/

section CharZero

variable [CharZero k] {D D'}

/-- **The canonical equivalence of an absolute root datum with itself through an automorphism of `G`
is the identity exactly when the automorphism is inner**, in characteristic zero. -/
theorem comparison_eq_id_iff
    {f : baseChange (K := AlgebraicClosure k) H.obj ≅ baseChange (K := AlgebraicClosure k) H.obj} :
    D.comparison D f = Equiv.id D.rootDatum ↔
      ∃ g : GaloisPoints k H.obj (AlgebraicClosure k), f = conjIso g := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ D.comparison_conjIso g⟩
  have hf := D.isConjugation_comparison D f
  rw [h, isConjugation_iff, Equiv.weightEquiv_id, characterMulEquiv_refl,
    HopfIdeal.isCharacterConjugation_iff, BialgHom.isConjugationEquiv_iff,
    ← torusRestriction_def] at hf
  obtain ⟨g, hg⟩ := hf
  obtain ⟨g, rfl⟩ := (baseChangeEquiv k _ H.obj).surjective g
  -- On the torus, `f` agrees with the inner automorphism of `g`.
  obtain ⟨T, hT⟩ := D.isMaximalTorus_baseChange.exists_splitMaximalTorus
  have hc : T.comapOfIso f = T.comapOfIso (conjIso g) := by
    ext1
    refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ sub_eq_zero.mp ?_)
    have hx : D.torusRestriction (f.hom.hom x - (conjIso g).hom.hom x) = 0 := by
      have hx := DFunLike.congr_fun hg x
      simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, BialgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_refl, AlgEquiv.coe_refl, id_eq] at hx
      rw [map_sub, sub_eq_zero, ← hx, conjIso_def]
      exact congrArg D.torusRestriction
        (DFunLike.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom _ _) x).symm
    rw [torusRestriction_eq_zero_iff, ← hT, SplitMaximalTorus.definingIdeal_eq_kerOfSurjective,
      HopfIdeal.mem_kerOfSurjective, map_sub] at hx
    simpa only [SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply] using hx
  have hH := D.reductive.baseChange (K := AlgebraicClosure k)
  obtain ⟨τ, hτ, rfl⟩ := T.comapOfIso_eq_comapOfIso_iff.mp hc
  obtain ⟨g', hg'⟩ := mem_range_innerAut_iff.mp (T.fixingAut_le_range_innerAut hH hτ)
  exact ⟨g * g', by rw [hg', conjIso_mul]⟩

/-- **Two isomorphisms `G ≃ G'` over the algebraic closure have the same canonical equivalence
exactly when they differ by an inner automorphism of `G`**, in characteristic zero. -/
theorem comparison_eq_comparison_iff
    {e f : baseChange (K := AlgebraicClosure k) H'.obj ≅
      baseChange (K := AlgebraicClosure k) H.obj} :
    D.comparison D' f = D.comparison D' e ↔
      ∃ g : GaloisPoints k H.obj (AlgebraicClosure k), f = e ≪≫ conjIso g := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ D.comparison_trans_conjIso D' e g⟩
  obtain ⟨g, hg⟩ := (comparison_eq_id_iff (D := D) (f := e.symm ≪≫ f)).mp <| by
    rw [← D.comp_comparison D' D, h, comp_comparison, Iso.symm_self_id, comparison_self]
  exact ⟨g, by rw [← hg, Iso.self_symm_id_assoc]⟩

variable (D) in
/-- **The automorphisms of `G` over the algebraic closure which act trivially on the based root
datum are the inner automorphisms**, in characteristic zero. -/
@[simp]
theorem ker_autAction :
    D.autAction.ker = (baseChange (K := AlgebraicClosure k) H.obj).innerAut.range := by
  ext a
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_autAction_apply, OneMemClass.coe_one,
    Equiv.one_eq_id, comparison_eq_id_iff, ← inv_mem_iff, mem_range_innerAut_iff, Aut.inv_asIso]

/-! ### Inner twists -/

variable {e : baseChange (K := AlgebraicClosure k) H'.obj ≅
  baseChange (K := AlgebraicClosure k) H.obj}

variable (D D') in
/-- **A Galois automorphism `σ` changes `ψ` by an inner automorphism of `G` exactly when `ψ`
intertwines the actions of `σ` on the based root data**, in characteristic zero. -/
theorem exists_scalarConj_eq_iff_autCongr_comparison_galoisAction
    {σ : Field.absoluteGaloisGroup k} :
    (∃ g : GaloisPoints k H.obj (AlgebraicClosure k),
      e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) ↔
        (D.comparison D' e).autCongr (D.galoisAction σ) = D'.galoisAction σ := by
  rw [autCongr_comparison_galoisAction_eq_iff, comparison_eq_comparison_iff]
  exact exists_congr fun g ↦ scalarConjIso_eq_trans_conjIso_iff.symm

variable (D D') in
/-- **The inner twists are the isomorphisms over the algebraic closure which commute with the Galois
actions on the based root data**, in characteristic zero. -/
theorem isInnerTwist_iff_autCongr_comparison_comp_galoisAction :
    IsInnerTwist e ↔
      ((D.comparison D' e).autCongr : D.rootDatum.Aut →* D'.rootDatum.Aut).comp D.galoisAction =
        D'.galoisAction :=
  ⟨D.autCongr_comparison_comp_galoisAction D', fun h ↦ isInnerTwist_iff.mpr fun σ ↦
    (D.exists_scalarConj_eq_iff_autCongr_comparison_galoisAction D').mpr (DFunLike.congr_fun h σ)⟩

variable (D D') in
/-- If the Galois group acts trivially on the based root data of `G` and `G'`, then every
isomorphism between them over the algebraic closure is an inner twist, in characteristic zero. -/
theorem isInnerTwist_of_galoisAction_eq_one (h : D.galoisAction = 1) (h' : D'.galoisAction = 1) :
    IsInnerTwist e :=
  (D.isInnerTwist_iff_autCongr_comparison_comp_galoisAction D').mpr <| by
    rw [h, h', MonoidHom.comp_one]

end CharZero

/-! ### Inner forms of split groups -/

section Split

variable {r : ℕ} (T' : SplitMaximalTorus k H'.obj r)
  {e : baseChange (K := AlgebraicClosure k) H'.obj ≅ baseChange (K := AlgebraicClosure k) H.obj}

include D T' in
/-- A group with a split maximal torus which is isomorphic to `G` over the algebraic closure has an
absolute root datum on which the Galois group acts trivially. -/
private theorem exists_galoisAction_eq_one
    (e : baseChange (K := AlgebraicClosure k) H'.obj ≅ baseChange (K := AlgebraicClosure k) H.obj) :
    ∃ D' : AbsoluteRootData H' ι X Y, D'.galoisAction = 1 := by
  obtain ⟨D', hT, -⟩ := D.exists_torus_eq_rootDatum_eq
    (T'.isMaximalTorus_geometricFiber (AlgebraicClosure k)) e
  exact ⟨D', D'.galoisAction_eq_one_of_split (hT ▸ T'.splitTorus_quotient)⟩

include T' in
/-- **The Galois group acts trivially on the based root datum of an inner form of a split
group.** -/
theorem galoisAction_eq_one_of_isInnerTwist (h : IsInnerTwist e) : D.galoisAction = 1 := by
  obtain ⟨D', hD'⟩ := D.exists_galoisAction_eq_one T' e
  rw [← MonoidHom.ker_eq_top_iff, D.ker_galoisAction_eq_of_isInnerTwist D' h, hD',
    MonoidHom.ker_one]

include T' in
/-- **A form of a split group is an inner form exactly when the Galois group acts trivially on its
based root datum**, in characteristic zero. Here `G'` has a split maximal torus and `e` is the
coordinate map of an isomorphism `G ≃ G'` over the algebraic closure. -/
theorem isInnerTwist_iff_galoisAction_eq_one [CharZero k] :
    IsInnerTwist e ↔ D.galoisAction = 1 := by
  refine ⟨D.galoisAction_eq_one_of_isInnerTwist T', fun h ↦ ?_⟩
  obtain ⟨D', hD'⟩ := D.exists_galoisAction_eq_one T' e
  exact D.isInnerTwist_of_galoisAction_eq_one D' h hD'

end Split

end TauCeti.AbsoluteRootData
