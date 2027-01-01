/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.MapDomain
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.InnerForm
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Reductive
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange

/-!
# The `σ`-centralizer is an inner form of the centralizer of a rational Newton representative

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `G` an affine group over `E` and `b ∈ G(Breve E)`. Suppose that the
class of `b` in Kottwitz's set `B(G)` has a rational Newton representative `ν : D → G`, that is, a
homomorphism over `E` whose base change to `Breve E` is conjugate to the Newton morphism `ν_b`. For
`G = GL_n` every class has one
(`TauCeti.MaxUnramifiedCompletion.KottwitzSet.existsUnique_antitone_isNewtonRepresentative`).

Let `Z_G(ν)` be the centralizer of `ν`, a closed subgroup of `G` over `E`. This file shows that the
`σ`-centralizer `J_b` is an inner form of `Z_G(ν)`. More precisely, there are `g ∈ G(Breve E)` and
`c ∈ Z_G(ν)(Breve E)` with `c = g b σ(g)⁻¹` in `G(Breve E)`, such that the Newton morphism of `c` is
`ν : D → Z_G(ν)` (`KottwitzSet.IsNewtonRepresentative.exists_mul_mul_mapValue_inv_eq_mapDomain`).
Given such `g` and `c`, conjugation by `g` is an isomorphism over `E` from `J_b`
to the `σ`-centralizer of `c` in `Z_G(ν)`. Here `c` is basic in `Z_G(ν)`, so there is an isomorphism
`ψ : Z_G(ν) ≅ J_b` over `Breve E` with

`σ(ψ) = ψ ∘ Ad(c)`.

The composite of `ψ` with the embedding of `J_b` into `G` is the inclusion of `Z_G(ν)` followed by
conjugation by `g⁻¹`, and `ψ` carries `ν` to the central Newton morphism `D → J_b`.

If `G` is reductive and quasi-split, then `Z_G(ν)` is a Levi subgroup. This file does not assume
that, and it does not show that a rational Newton representative exists.

## Main definitions

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`. As usual, isomorphisms of groups
are given by their coordinate maps, in the opposite direction.

* `sigmaCentralizerIsoSigmaCentralizer`: the isomorphism over `E` between `J_b` and the
  `σ`-centralizer of `c` in `Z_G(ν)`.
* `sigmaCentralizerBaseChangeIsoCentralizer`: the isomorphism `ψ` over `Breve E`.
* `KottwitzSet.sigmaCentralizerEquivCentralizer`: the bijection `B(J_b) ≃ B(Z_G(ν))`.

## Main results

* `scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom`: `σ(ψ) = ψ ∘ Ad(c)`.
* `toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom`:
  compatibility of `ψ` with the embeddings into `G`.
* `toCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom`: `ψ` carries `ν` to the central
  Newton morphism of `J_b`.
* `KottwitzSet.IsNewtonRepresentative.exists_scalarConj_eq`: the existence of `c` and `ψ`, for a
  class with a rational Newton representative.
* `KottwitzSet.mapDomain_sigmaCentralizerEquivCentralizer_mk`: the composite of the bijection
  `B(J_b) ≃ B(Z_G(ν))` with `B(Z_G(ν)) → B(G)`.
* `KottwitzSet.IsNewtonRepresentative.reductive_sigmaCentralizer_iff`: if `J_b` and `Z_G(ν)`
  are of finite type, for instance if `G` is, then `J_b` is reductive if and only if `Z_G(ν)` is, in
  every characteristic.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–6.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.
-/

public section

open CategoryTheory ValuativeRel WithConv
open TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
  {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} {b g : WithConv (H →ₐ[E] Breve E)}
  {c : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E)}

/-- **The `σ`-centralizer lies in the centralizer of the Newton morphism.** Let `c` be an element of
`Z_G(ν)(Breve E)` whose Newton morphism is `ν : D → Z_G(ν)`. The inclusion `Z_G(ν) → G` induces an
isomorphism from the `σ`-centralizer of `c` in `Z_G(ν)` to the `σ`-centralizer of `c` in `G`. -/
theorem isIso_twistedCentralizerMap_mkBialgHom_centralizer
    (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) :
    IsIso (twistedCentralizerMap (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1)
      (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
      (rfl : _ = BialgHom.mapDomain (A := Breve E) _ c)) := by
  refine (isIso_twistedCentralizerMap_iff _ _ _
    (Bialgebra.Quotient.mkBialgHom_surjective (R := E) _)).2 fun x hx ↦ ?_
  rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem,
    HopfIdeal.mem_toIdeal] at hx
  have hmem := one_tmul_mem_baseChangeHopfIdeal (K := Breve E) (H := .of E H) hx
  rw [← BialgHom.centralizerHopfIdeal_monoidAlgebraBaseChange,
    ← ν.newtonHom_mapDomain_mkBialgHom_centralizer_eq_iff.2 hc,
    ← kerOfSurjective_toBaseChangeTwistedCentralizer] at hmem
  exact (HopfIdeal.mem_kerOfSurjective _ _).1 hmem

/-! ### The isomorphisms -/

/-- **The `σ`-centralizer of `b` is a `σ`-centralizer in `Z_G(ν)`.** Let `g b σ(g)⁻¹` be the image
of an element `c` of `Z_G(ν)(Breve E)` whose Newton morphism is `ν : D → Z_G(ν)`. This is the
coordinate map of the isomorphism over `E` from the `σ`-centralizer of `c` in `Z_G(ν)` to `J_b`,
which is conjugation by `g⁻¹` on points
(`coe_sigmaCentralizerPointsMulEquiv_mapDomain_sigmaCentralizerIsoSigmaCentralizer_hom`). -/
noncomputable def sigmaCentralizerIsoSigmaCentralizer
    (h : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c)
    (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) :
    sigmaCentralizer b ≅ sigmaCentralizer c :=
  ((twistedCentralizerPointsIso (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b).isoOfTwistedConj (twistedCentralizerPointsIso _ _)
      g h).symm ≪≫ @asIso _ _ _ _ _ (isIso_twistedCentralizerMap_mkBialgHom_centralizer hc)

/-- **The isomorphism `ψ : Z_G(ν) ≅ J_b` over `Breve E`**, on coordinate rings. Here `g b σ(g)⁻¹` is
the image of an element `c` of `Z_G(ν)(Breve E)` whose Newton morphism is `ν : D → Z_G(ν)`. It is
the composite of the isomorphism between `Z_G(ν)` and the `σ`-centralizer of the basic element `c`
of `Z_G(ν)` with `sigmaCentralizerIsoSigmaCentralizer`. -/
noncomputable def sigmaCentralizerBaseChangeIsoCentralizer
    (h : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c)
    (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) :
    baseChange (K := Breve E) (sigmaCentralizer b) ≅ baseChange (K := Breve E)
      (_root_.CommHopfAlgCat.of E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)) :=
  (baseChangeFunctor (K := Breve E)).mapIso (sigmaCentralizerIsoSigmaCentralizer h hc) ≪≫
    sigmaCentralizerBaseChangeIsoOfIsBasic (KottwitzSet.isBasic_mk_of_newtonHom_eq_toCentralizer hc)

section

variable
  (h : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c)
  (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E))

/-- The isomorphism `ψ` is the base change of `sigmaCentralizerIsoSigmaCentralizer`, followed by the
isomorphism of the `σ`-centralizer of a basic element with the whole group. -/
theorem sigmaCentralizerBaseChangeIsoCentralizer_def :
    sigmaCentralizerBaseChangeIsoCentralizer h hc =
      (baseChangeFunctor (K := Breve E)).mapIso (sigmaCentralizerIsoSigmaCentralizer h hc) ≪≫
        sigmaCentralizerBaseChangeIsoOfIsBasic
          (KottwitzSet.isBasic_mk_of_newtonHom_eq_toCentralizer hc) :=
  (rfl)

/-- The isomorphism `sigmaCentralizerIsoSigmaCentralizer` is the composite of the homomorphism from
the `σ`-centralizer of `c` in `Z_G(ν)` to that of `g b σ(g)⁻¹` in `G`, which is induced by the
inclusion, with the change of representative by `g`. The statement is in coordinates. -/
theorem sigmaCentralizerIsoSigmaCentralizer_hom :
    (sigmaCentralizerIsoSigmaCentralizer h hc).hom =
      ((twistedCentralizerPointsIso (σ := (frobenius E : Breve E →ₐ[E] Breve E))
        (fun _ ↦ frobenius_eq_self_iff.1) b).isoOfTwistedConj
          (twistedCentralizerPointsIso (fun _ ↦ frobenius_eq_self_iff.1) _) g h).inv ≫
        twistedCentralizerMap (σ := (frobenius E : Breve E →ₐ[E] Breve E))
          (fun _ ↦ frobenius_eq_self_iff.1)
          (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
          (b := c) rfl :=
  (rfl)

/-- **The isomorphism between the `σ`-centralizers of `c` and of `b`, on points**, sends
`x ∈ J_c(A)` to `g⁻¹ x g`. Here `J_c(A) ⊆ Z_G(ν)(A ⊗[E] Breve E)` is the group of the points `x` of
`Z_G(ν)` with `x c = c σ(x)`. -/
-- `simp↓`: use this before `BialgHom.mapDomain_apply` rewrites the inner `BialgHom.mapDomain`.
@[simp↓]
theorem coe_sigmaCentralizerPointsMulEquiv_mapDomain_sigmaCentralizerIsoSigmaCentralizer_hom
    {A : Type u} [CommRing A] [Algebra E A] (x : WithConv (sigmaCentralizer c →ₐ[E] A)) :
    (sigmaCentralizerPointsMulEquiv b A
        (BialgHom.mapDomain (sigmaCentralizerIsoSigmaCentralizer h hc).hom.hom x) :
          WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] A ⊗[E] Breve E) g)⁻¹ *
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E)
          (BialgHom.centralizerHopfIdeal ν).toIdeal)
          (sigmaCentralizerPointsMulEquiv c A x : WithConv (_ →ₐ[E] A ⊗[E] Breve E)) *
        AlgHom.mapValue (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] A ⊗[E] Breve E) g := by
  let ρ := twistedCentralizerMap (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1)
    (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
    (b := c) rfl
  have h1 := (twistedCentralizerPointsIso (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b).coe_hom_app_mapDomain_isoOfTwistedConj_inv
      (twistedCentralizerPointsIso (fun _ ↦ frobenius_eq_self_iff.1) _) g h (.of E A)
      (BialgHom.mapDomain ρ.hom x)
  have h2 := coe_twistedCentralizerPointsMulEquiv_mapDomain_twistedCentralizerMap
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1)
    (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
    (b := c) rfl x
  rw [sigmaCentralizerPointsMulEquiv_def, sigmaCentralizerPointsMulEquiv_def]
  -- The steps are composed as terms, because `rw` does not unfold `sigmaCentralizer`.
  exact (congrArg (fun y ↦ (twistedCentralizerPointsMulEquiv _ b A y).val)
    ((congrArg (BialgHom.mapDomain ·.hom x) (sigmaCentralizerIsoSigmaCentralizer_hom h hc)).trans
      (DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) x))).trans <|
      (congrArg Subtype.val
        (twistedCentralizerPointsIso_hom_app_apply _ b (.of E A) _)).symm.trans <|
        h1.trans <| congrArg (fun y ↦ (AlgHom.mapValue _ g)⁻¹ * y * AlgHom.mapValue _ g) <|
          (congrArg Subtype.val
            (twistedCentralizerPointsIso_hom_app_apply _ _ (.of E A) _)).trans h2

/-- **The inverse isomorphism on points** sends `x ∈ J_b(A)` to the point of `J_c(A)`, a subgroup of
`Z_G(ν)(A ⊗[E] Breve E)`, whose image in `G(A ⊗[E] Breve E)` is `g x g⁻¹`. -/
-- `simp↓`: use this before `BialgHom.mapDomain_apply` rewrites the terms `BialgHom.mapDomain`.
@[simp↓]
theorem mapDomain_sigmaCentralizerPointsMulEquiv_mapDomain_sigmaCentralizerIsoSigmaCentralizer_inv
    {A : Type u} [CommRing A] [Algebra E A] (x : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E)
        (BialgHom.centralizerHopfIdeal ν).toIdeal)
        (sigmaCentralizerPointsMulEquiv c A
          (BialgHom.mapDomain (sigmaCentralizerIsoSigmaCentralizer h hc).inv.hom x) :
            WithConv (_ →ₐ[E] A ⊗[E] Breve E)) =
      AlgHom.mapValue (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] A ⊗[E] Breve E) g *
        (sigmaCentralizerPointsMulEquiv b A x : WithConv (H →ₐ[E] A ⊗[E] Breve E)) *
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight :
          Breve E →ₐ[E] A ⊗[E] Breve E) g)⁻¹ := by
  have key := coe_sigmaCentralizerPointsMulEquiv_mapDomain_sigmaCentralizerIsoSigmaCentralizer_hom
    h hc (BialgHom.mapDomain (sigmaCentralizerIsoSigmaCentralizer h hc).inv.hom x)
  have hx : BialgHom.mapDomain (sigmaCentralizerIsoSigmaCentralizer h hc).hom.hom
      (BialgHom.mapDomain (sigmaCentralizerIsoSigmaCentralizer h hc).inv.hom x) = x := by
    rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
    exact toConv_comp_inv_comp_hom (sigmaCentralizerIsoSigmaCentralizer h hc) (A := .of E A) x
  rw [hx] at key
  rw [key]
  group

/-- **`J_b` is an inner form of `Z_G(ν)`**: the isomorphism `ψ : Z_G(ν) ≅ J_b` over `Breve E`
satisfies `σ(ψ) = ψ ∘ Ad(c)`. -/
theorem scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom :
    (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom.hom.scalarConj (frobenius E) =
      ((sigmaCentralizerBaseChangeIsoCentralizer h hc).hom ≫
        (conjIso (equiv E (_root_.CommHopfAlgCat.of E _) (Breve E) c)).hom).hom := by
  simp only [sigmaCentralizerBaseChangeIsoCentralizer, Iso.trans_hom, Functor.mapIso_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp]
  rw [scalarConj_sigmaCentralizerBaseChangeIsoOfIsBasic_hom, _root_.CommHopfAlgCat.hom_comp,
    hom_baseChangeMap, BialgHom.scalarConj_baseChange]
  exact BialgHom.comp_assoc _ _ _

/-- **Compatibility with the embeddings into `G`.** The composite of `ψ : Z_G(ν) ≅ J_b` with the
embedding `J_b → G` over `Breve E` is the inclusion `Z_G(ν) → G` followed by `Ad(g⁻¹)`. The
statement is in coordinates, which reverses the order of composition. -/
@[simp]
theorem toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom :
    toBaseChangeTwistedCentralizer (σ := (frobenius E : Breve E →ₐ[E] Breve E))
        (fun _ ↦ frobenius_eq_self_iff.1) b ≫
          (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom =
      (conjIso (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) g)).inv ≫
        baseChangeMap (K := Breve E) (_root_.CommHopfAlgCat.ofHom
          (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)) := by
  refine (Iso.eq_inv_comp _).2 ?_
  let e := sigmaCentralizerBaseChangeIsoOfIsBasic
    (KottwitzSet.isBasic_mk_of_newtonHom_eq_toCentralizer hc)
  let φ := (twistedCentralizerPointsIso (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b).isoOfTwistedConj
      (twistedCentralizerPointsIso (fun _ ↦ frobenius_eq_self_iff.1) _) g h
  let ρ := twistedCentralizerMap (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1)
    (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
    (b := c) rfl
  have h1 := toBaseChangeTwistedCentralizer_comp_baseChangeMap_isoOfTwistedConj_hom_assoc
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) g h
    (baseChangeMap (K := Breve E) (sigmaCentralizerIsoSigmaCentralizer h hc).hom ≫ e.hom)
  have h2 := toBaseChangeTwistedCentralizer_comp_baseChangeMap_twistedCentralizerMap_assoc
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1)
    (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
    (b := c) rfl e.hom
  have h3 : φ.hom ≫ (sigmaCentralizerIsoSigmaCentralizer h hc).hom = ρ :=
    (congrArg (φ.hom ≫ ·) (sigmaCentralizerIsoSigmaCentralizer_hom h hc)).trans
      (φ.hom_inv_id_assoc ρ)
  have h4 : baseChangeMap (K := Breve E) φ.hom ≫
      baseChangeMap (K := Breve E) (sigmaCentralizerIsoSigmaCentralizer h hc).hom ≫ e.hom =
        baseChangeMap (K := Breve E) ρ ≫ e.hom :=
    (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ e.hom) ((baseChangeMap_comp _ _).symm.trans (congrArg _ h3))
  have h5 := (congrArg (· ≫ e.hom) (sigmaCentralizerBaseChangeIsoOfIsBasic_inv
    (KottwitzSet.isBasic_mk_of_newtonHom_eq_toCentralizer hc)).symm).trans e.inv_hom_id
  -- The steps are composed as terms, because `rw` does not unfold `sigmaCentralizer`.
  exact h1.symm.trans <| (congrArg (_ ≫ ·) h4).trans <| h2.trans <|
    (congrArg (_ ≫ ·) h5).trans (Category.comp_id _)

-- `@[reassoc]` leaves the left side as `(i ≫ e.hom) ≫ k`: the codomain of `i` and the domain of
-- `e.hom` agree only after unfolding `sigmaCentralizer`, which `simp` does not do for
-- `Category.assoc`. So the reassociated form is stated by hand.
/-- The reassociated form of
`toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom`, for a composite
with a further homomorphism `k`. -/
@[simp]
theorem toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom_assoc
    {Z : _root_.CommHopfAlgCat (Breve E)}
    (k : baseChange (K := Breve E)
      (_root_.CommHopfAlgCat.of E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)) ⟶ Z) :
    toBaseChangeTwistedCentralizer (σ := (frobenius E : Breve E →ₐ[E] Breve E))
        (fun _ ↦ frobenius_eq_self_iff.1) b ≫
          (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom ≫ k =
      (conjIso (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) g)).inv ≫
        baseChangeMap (K := Breve E) (_root_.CommHopfAlgCat.ofHom
          (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)) ≫
            k :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ k) <|
    toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc).trans <|
      Category.assoc _ _ _

/-- **The isomorphism `ψ : Z_G(ν) ≅ J_b` carries `ν` to the central Newton morphism `D → J_b`.** -/
-- `simp↓`: use this before `simp` unfolds the coordinate ring of `(J_b)_{Breve E}`, an implicit
-- argument of `BialgHom.comp`, to a tensor product. After that the left side does not match.
@[simp↓]
theorem toCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom :
    (ν.toCentralizer.monoidAlgebraBaseChange (Breve E)).comp
        (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom.hom =
      (sigmaCentralizerNewtonHom b).monoidAlgebraBaseChange (Breve E) := by
  let k := conjIso (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) g)
  refine BialgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := toBaseChangeTwistedCentralizer_surjective
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b x
  obtain ⟨z, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective k.hom).1 inferInstance).2 y
  have h1 := congr(($((Iso.eq_inv_comp _).1
    (toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc))).hom z)
  rw [hom_baseChangeMap, _root_.CommHopfAlgCat.hom_ofHom] at h1
  have h2 := DFunLike.congr_fun (monoidAlgebraBaseChange_sigmaCentralizerNewtonHom_comp b)
    (k.hom.hom z)
  have h3 : newtonHom b (k.hom.hom z) = ν.monoidAlgebraBaseChange (Breve E) z := by
    rw [← ν.newtonHom_mapDomain_mkBialgHom_centralizer_eq_iff.2 hc, ← h,
      newtonHom_mul_mul_mapValue_inv, BialgHom.comp_apply]
    simp only [k, conjIso_def, _root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
      baseChangeEquiv_apply, MulEquiv.symm_apply_apply]
  have h4 := DFunLike.congr_fun (BialgHom.monoidAlgebraBaseChange_comp ν.toCentralizer (Breve E)
    (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)) z
  rw [BialgHom.toCentralizer_comp_mkBialgHom] at h4
  -- The steps are composed as terms, because `rw` does not unfold `sigmaCentralizer`.
  exact (congrArg (ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) h1).trans
    (h4.symm.trans (h3.symm.trans h2.symm))

end

namespace KottwitzSet

/-! ### The bijection of Kottwitz sets -/

/-- **The bijection `B(J_b) ≃ B(Z_G(ν))`**, given by `[x] ↦ [ψ⁻¹(x) c]` for the isomorphism
`ψ : Z_G(ν) ≅ J_b` over `Breve E` (`sigmaCentralizerEquivCentralizer_mk`). -/
noncomputable def sigmaCentralizerEquivCentralizer
    (h : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c)
    (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) :
    KottwitzSet E (sigmaCentralizer b) ≃
      KottwitzSet E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal) :=
  AlgHom.TwistedConjClasses.innerTwistEquiv (sigmaCentralizerBaseChangeIsoCentralizer h hc) c
    (scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc)

section

variable
  (h : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
    BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c)
  (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E))

/-- The bijection `sigmaCentralizerEquivCentralizer` is the general bijection
`AlgHom.TwistedConjClasses.innerTwistEquiv` for `sigmaCentralizerBaseChangeIsoCentralizer`. -/
theorem sigmaCentralizerEquivCentralizer_def : sigmaCentralizerEquivCentralizer h hc =
    AlgHom.TwistedConjClasses.innerTwistEquiv (sigmaCentralizerBaseChangeIsoCentralizer h hc) c
      (scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc) :=
  (rfl)

/-- The bijection sends the class of `x` to the class of `ψ⁻¹(x) c`. -/
@[simp]
theorem sigmaCentralizerEquivCentralizer_mk
    (x : WithConv (sigmaCentralizer b →ₐ[E] Breve E)) :
    sigmaCentralizerEquivCentralizer h hc (.mk _ x) =
      .mk _ ((equiv E (_root_.CommHopfAlgCat.of E _) (Breve E)).symm
        (mapOver (sigmaCentralizerBaseChangeIsoCentralizer h hc).inv
          (equiv E (sigmaCentralizer b) (Breve E) x)) * c) :=
  AlgHom.TwistedConjClasses.innerTwistEquiv_mk _ _ _ x

/-- The inverse bijection sends the class of `d` to the class of `ψ(d c⁻¹)`. -/
@[simp]
theorem sigmaCentralizerEquivCentralizer_symm_mk
    (d : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E)) :
    (sigmaCentralizerEquivCentralizer h hc).symm (.mk _ d) =
      .mk _ ((equiv E (sigmaCentralizer b) (Breve E)).symm
        (mapOver (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom
          (equiv E (_root_.CommHopfAlgCat.of E _) (Breve E) (d * c⁻¹)))) :=
  AlgHom.TwistedConjClasses.innerTwistEquiv_symm_mk
    (sigmaCentralizerBaseChangeIsoCentralizer h hc) c
    (scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc) d

/-- The bijection `B(J_b) ≃ B(Z_G(ν))` sends the class of `1` to the class of `c`. -/
-- `simp↓`: use this before `sigmaCentralizerEquivCentralizer_mk` rewrites the class of `1`.
@[simp↓]
theorem sigmaCentralizerEquivCentralizer_mk_one :
    sigmaCentralizerEquivCentralizer h hc (.mk _ 1) = .mk _ c := by
  rw [sigmaCentralizerEquivCentralizer, AlgHom.TwistedConjClasses.innerTwistEquiv_mk, map_one,
    map_one, map_one]
  -- `rw [one_mul]` does not see through the type `CommHopfAlgCat.of E _` of the first factor.
  exact congrArg (MonoidHom.TwistedConjClasses.mk _) (one_mul c)

/-- A class in `B(J_b)` is basic if and only if its image in `B(Z_G(ν))` is basic. -/
-- `simp↓`: use this before `sigmaCentralizerEquivCentralizer_mk` rewrites the image of a class.
@[simp↓]
theorem isBasic_sigmaCentralizerEquivCentralizer_iff {x : KottwitzSet E (sigmaCentralizer b)} :
    IsBasic (sigmaCentralizerEquivCentralizer h hc x) ↔ x.IsBasic := by
  rw [sigmaCentralizerEquivCentralizer]
  exact isBasic_innerTwistEquiv_iff _

/-- A class in `B(Z_G(ν))` is basic if and only if its preimage in `B(J_b)` is basic. -/
-- `simp↓`: use this before `sigmaCentralizerEquivCentralizer_symm_mk` rewrites the preimage of a
-- class.
@[simp↓]
theorem isBasic_sigmaCentralizerEquivCentralizer_symm_iff
    {x : KottwitzSet E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)} :
    IsBasic ((sigmaCentralizerEquivCentralizer h hc).symm x) ↔ x.IsBasic := by
  rw [← isBasic_sigmaCentralizerEquivCentralizer_iff h hc, Equiv.apply_symm_apply]

/-- **The composite `B(J_b) ≃ B(Z_G(ν)) → B(G)`** sends the class of
`x ∈ J_b(Breve E) ⊆ G(Breve E ⊗[E] Breve E)` to the class of `x' b`, where `x' ∈ G(Breve E)` is the
image of `x` under the multiplication `Breve E ⊗[E] Breve E → Breve E`. So it does not depend on `g`
and `c`, and it sends the class of `1` to the class of `b`. -/
-- `simp↓`: use this before `sigmaCentralizerEquivCentralizer_mk` rewrites the inner class.
@[simp↓]
theorem mapDomain_sigmaCentralizerEquivCentralizer_mk
    (x : WithConv (sigmaCentralizer b →ₐ[E] Breve E)) :
    AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E)
        (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal)
        (sigmaCentralizerEquivCentralizer h hc (.mk _ x)) =
      .mk _ (AlgHom.mapValue (Algebra.TensorProduct.lmul' E)
        (sigmaCentralizerPointsMulEquiv b (Breve E) x : WithConv (H →ₐ[E] _)) * b) := by
  rw [sigmaCentralizerPointsMulEquiv_def, sigmaCentralizerEquivCentralizer_mk,
    AlgHom.TwistedConjClasses.mapDomain_mk, map_mul, ← h, MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  let i := toBaseChangeTwistedCentralizer (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b
  let m := equiv E (sigmaCentralizer b) (Breve E) x
  let n := mapOver (sigmaCentralizerBaseChangeIsoCentralizer h hc).inv m
  -- The embedding of `Z_G(ν)` maps the point `n` to the conjugate by `g` of the image of `x`.
  -- The steps are composed as terms, because `rw` does not unfold `sigmaCentralizer` in the types
  -- of `i` and `m`.
  have hn : mapOver (i ≫ (sigmaCentralizerBaseChangeIsoCentralizer h hc).hom) n = mapOver i m :=
    (mapOver_comp _ _ _).trans (congrArg _ (mapOver_hom_mapOver_inv _ _))
  have hq := congrArg (mapOver · n) <| (Iso.eq_inv_comp _).1 <|
    toBaseChangeTwistedCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc
  have hi : mapOver i m = equiv E (_root_.CommHopfAlgCat.of E H) (Breve E) _ :=
    (MulEquiv.symm_apply_eq _).1
      (equiv_symm_mapOver_toBaseChangeTwistedCentralizer (L := Breve E) _ b x)
  have key : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E)
      (BialgHom.centralizerHopfIdeal ν).toIdeal) ((equiv E _ (Breve E)).symm n) * g =
        g * AlgHom.mapValue (Algebra.TensorProduct.lmul' E)
          (twistedCentralizerPointsMulEquiv _ b (Breve E) x : WithConv (H →ₐ[E] _)) := by
    refine (equiv E (_root_.CommHopfAlgCat.of E H) (Breve E)).injective ?_
    rw [map_mul, map_mul]
    refine eq_mul_inv_iff_mul_eq.1 <| (map_equiv _ _).symm.trans <|
      (congrArg _ (MulEquiv.apply_symm_apply _ _)).trans <|
        (mapOver_baseChangeMap _ _).symm.trans <| hq.symm.trans <|
          (mapOver_comp _ _ _).trans <| (mapOver_conjIso_hom _ _).trans ?_
    exact congrArg (fun y ↦ equiv E _ (Breve E) g * y * (equiv E _ (Breve E) g)⁻¹) (hn.trans hi)
  have aux {M : Type u} [Group M] {q g a b s : M} (h : q * g = g * a) :
      g * (a * b) * s = q * (g * b * s) := by
    simp only [← mul_assoc, h]
  exact ⟨g, aux (M := WithConv (H →ₐ[E] Breve E)) key⟩

end

/-! ### Classes with a rational Newton representative -/

/-- **`J_b` is an inner form of `Z_G(ν)` for every rational Newton representative `ν` of the class
of `b`.** There are a basic element `c` of `Z_G(ν)(Breve E)` whose image in `B(G)` is the class of
`b`, and an isomorphism `ψ : Z_G(ν) ≅ J_b` over `Breve E`, with coordinate map `e`, such that
`σ(ψ) = ψ ∘ Ad(c)`. It carries `ν` to the central Newton morphism `D → J_b`. -/
theorem IsNewtonRepresentative.exists_scalarConj_eq
    (hν : IsNewtonRepresentative (.mk _ b : KottwitzSet E H) ν) :
    ∃ (c : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E))
      (e : baseChange (K := Breve E) (sigmaCentralizer b) ≅ baseChange (K := Breve E)
        (_root_.CommHopfAlgCat.of E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal))),
      IsBasic (.mk _ c : KottwitzSet E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)) ∧
      AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E)
        (Bialgebra.Quotient.mkBialgHom (R := E) _) (.mk _ c) = .mk _ b ∧
      e.hom.hom.scalarConj (frobenius E) =
        (e.hom ≫ (conjIso (equiv E (_root_.CommHopfAlgCat.of E _) (Breve E) c)).hom).hom ∧
      (ν.toCentralizer.monoidAlgebraBaseChange (Breve E)).comp e.hom.hom =
        (sigmaCentralizerNewtonHom b).monoidAlgebraBaseChange (Breve E) := by
  obtain ⟨g, c, h, hc⟩ := hν.exists_mul_mul_mapValue_inv_eq_mapDomain
  refine ⟨c, sigmaCentralizerBaseChangeIsoCentralizer h hc,
    KottwitzSet.isBasic_mk_of_newtonHom_eq_toCentralizer hc, ?_,
    scalarConj_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc,
    toCentralizer_comp_sigmaCentralizerBaseChangeIsoCentralizer_hom h hc⟩
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  exact ⟨g, h⟩

/-- **`J_b` is reductive if and only if `Z_G(ν)` is**, in every characteristic, for a rational
Newton representative `ν` of the class of `b`. Both groups are defined over `E`, and both are
assumed to be of finite type. This holds if `G` is of finite type. -/
theorem IsNewtonRepresentative.reductive_sigmaCentralizer_iff
    [Algebra.FiniteType E (sigmaCentralizer b)]
    [Algebra.FiniteType E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)]
    (hν : IsNewtonRepresentative (.mk _ b : KottwitzSet E H) ν) :
    reductiveCommHopfAlgProperty E (.of E (sigmaCentralizer b)) ↔
      reductiveCommHopfAlgProperty E (.of E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)) := by
  obtain ⟨g, c, h, hc⟩ := hν.exists_mul_mul_mapValue_inv_eq_mapDomain
  exact ((reductiveCommHopfAlgProperty E).prop_iff_of_iso
    (InducedCategory.isoMk (sigmaCentralizerIsoSigmaCentralizer h hc))).trans
      (reductive_sigmaCentralizer_iff_of_isBasic (isBasic_mk_of_newtonHom_eq_toCentralizer hc))

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
