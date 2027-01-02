/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable

/-!
# The `σ`-centralizer of a point of a Weil restriction

Let `K' / K` be a finite extension of fields that is a torsor under a cyclic group with generator
`γ` of order `d`, that is, a cyclic Galois extension of degree `d`. Let `L` be an extension of `K`
with an automorphism `σ` and let `L'` be an extension of `K'` with an endomorphism `φ` over `K'`.
Suppose that the elements fixed by `σ` lie in `K` and those fixed by `φ` lie in `K'`. Let
`ψ : L ≃ₐ[K] L'` be an isomorphism which carries `σ ^ d` to `φ` and under which `σ` acts on the
image of `K'` in `L'` as `γ`.

Let `G₀` be an affine group over `K'` with coordinate ring `H`, let `Res G₀` be its Weil restriction
to `K`, and let `b` be a point of `Res G₀` over `L`. Let `c` be the point of `G₀` over `L'` that is
the evaluation of the norm `b * σ b * ⋯ * σ ^ (d - 1) b`. This file proves that

`J_b ≅ Res J_c`,

where `J_b` is the `σ`-centralizer of `b`, an affine group over `K`, and `J_c` is the
`φ`-centralizer of `c`, an affine group over `K'`. On points over a `K`-algebra `A` this is the
isomorphism `TauCeti.Algebra.WeilRestriction.twistedCentralizerBaseChangeEquiv` from `J_b(A)` to
`J_c(K' ⊗[K] A)`.

## Main definitions

* `TauCeti.CommHopfAlgCat.twistedCentralizerWeilRestrictionIso`: the isomorphism `J_b ≅ Res J_c`.

## Main results

* `TauCeti.CommHopfAlgCat.evalPoints_mapDomain_twistedCentralizerWeilRestrictionIso_hom` and
  `TauCeti.CommHopfAlgCat.pointsMulEquiv_mapDomain_twistedCentralizerWeilRestrictionIso_inv`: the
  isomorphism and its inverse on points.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open CategoryTheory WithConv
open AlgHom (mapValue)
open Algebra.TensorProduct (congrInsertBaseChangeLeft)
open TauCeti.Algebra.WeilRestriction (evalPoints pointsMulEquiv twistedCentralizerBaseChangeEquiv)
open scoped TensorProduct

universe u

namespace TauCeti.CommHopfAlgCat

variable {K K' H L L' : Type u} [Field K] [Field K'] [Algebra K K'] [Module.Finite K K']
  [CommRing H] [HopfAlgebra K' H] [Field L] [Algebra K L] [Field L'] [Algebra K L'] [Algebra K' L']
  [IsScalarTower K K' L']
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G K'] [SMulCommClass G K K']
  [Algebra.IsFiniteEtaleTorsor G K K'] {γ : G} (hγ : ∀ g, g ∈ Subgroup.zpowers γ)
  {d : ℕ} (hd : orderOf γ = d) (ψ : L ≃ₐ[K] L') {σ : L ≃ₐ[K] L}
  (hσ : ∀ s, ψ (σ (ψ.symm (algebraMap K' L' s))) = algebraMap K' L' (γ • s))
  {φ : L' →ₐ[K'] L'} (hφ : ∀ a, φ (ψ a) = ψ ((⇑σ)^[d] a))
  (hσK : ∀ x, (σ : L →ₐ[K] L) x = x → x ∈ Set.range (algebraMap K L))
  (hφK : ∀ x, φ x = x → x ∈ Set.range (algebraMap K' L'))
  (b : WithConv (Algebra.WeilRestriction K K' H →ₐ[K] L))

/-- The points of `Res J_c` over `A` are the points of `J_c` over `K' ⊗[K] A`, so they are the
points of `J_b` over `A`. -/
private noncomputable def weilRestrictionPointsMulEquiv (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (Algebra.WeilRestriction K K' (twistedCentralizer hφK
        (evalPoints H (ψ : L →ₐ[K] L') ((mapValue (σ : L →ₐ[K] L)).twistedNorm d b))) →ₐ[K] A) ≃*
      AlgHom.twistedCentralizerBaseChange (σ : L →ₐ[K] L) A b :=
  (pointsMulEquiv K K' _ A).trans ((twistedCentralizerPointsMulEquiv hφK _ (K' ⊗[K] A)).trans
    (twistedCentralizerBaseChangeEquiv A hγ hd ψ hσ hφ b).symm)

variable {A : Type u} [CommRing A] [Algebra K A]
  (x : WithConv (Algebra.WeilRestriction K K' (twistedCentralizer hφK
    (evalPoints H (ψ : L →ₐ[K] L') ((mapValue (σ : L →ₐ[K] L)).twistedNorm d b))) →ₐ[K] A))
  (y : WithConv (twistedCentralizer hσK b →ₐ[K] A))

private theorem twistedCentralizerBaseChangeEquiv_weilRestrictionPointsMulEquiv :
    twistedCentralizerBaseChangeEquiv A hγ hd ψ hσ hφ b
        (weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A x) =
      twistedCentralizerPointsMulEquiv hφK _ (K' ⊗[K] A) (pointsMulEquiv K K' _ A x) := by
  rw [weilRestrictionPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]

private theorem mapValue_weilRestrictionPointsMulEquiv {B : Type u} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) :
    mapValue (_root_.Algebra.TensorProduct.map f (.id K L))
        (weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A x :
          WithConv (Algebra.WeilRestriction K K' H →ₐ[K] A ⊗[K] L)) =
      weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b B (mapValue f x) := by
  rw [← AlgHom.coe_twistedCentralizerBaseChangeMap_apply]
  refine congrArg Subtype.val ((twistedCentralizerBaseChangeEquiv B hγ hd ψ hσ hφ b).injective
    (Subtype.ext ?_))
  rw [Algebra.WeilRestriction.twistedCentralizerBaseChangeEquiv_twistedCentralizerBaseChangeMap,
    twistedCentralizerBaseChangeEquiv_weilRestrictionPointsMulEquiv,
    twistedCentralizerBaseChangeEquiv_weilRestrictionPointsMulEquiv,
    AlgHom.coe_twistedCentralizerBaseChangeMap_apply, mapValue_twistedCentralizerPointsMulEquiv,
    AlgHom.mapValue_apply, AlgHom.mapValue_apply, Algebra.WeilRestriction.pointsMulEquiv_naturality]

/-- **The `σ`-centralizer of a point of a Weil restriction.** Let `K' / K` be a cyclic Galois
extension of degree `d`. For a point `b` of `Res G₀` over `L`, the `σ`-centralizer of `b` is the
Weil restriction of the `φ`-centralizer of the point `c` of `G₀` over `L'`, where `c` is the
evaluation of the norm `b * σ b * ⋯ * σ ^ (d - 1) b`. -/
noncomputable def twistedCentralizerWeilRestrictionIso :
    twistedCentralizer hσK b ≅ _root_.CommHopfAlgCat.of K
      (Algebra.WeilRestriction K K' (twistedCentralizer hφK
        (evalPoints H (ψ : L →ₐ[K] L') ((mapValue (σ : L →ₐ[K] L)).twistedNorm d b)))) :=
  twistedCentralizerIsoOfPoints hσK b _
    (fun A ↦ weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A)
    fun f x ↦ mapValue_weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b x f.hom

private theorem twistedCentralizerPointsMulEquiv_mapDomain_weilRestrictionIso_hom :
    twistedCentralizerPointsMulEquiv hσK b A (BialgHom.mapDomain
        (twistedCentralizerWeilRestrictionIso hγ hd ψ hσ hφ hσK hφK b).hom.hom x) =
      weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A x := by
  rw [BialgHom.mapDomain_apply]
  exact twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom hσK b
    (.of K (Algebra.WeilRestriction K K' (twistedCentralizer hφK
        (evalPoints H (ψ : L →ₐ[K] L') ((mapValue (σ : L →ₐ[K] L)).twistedNorm d b)))))
    (fun A ↦ weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A)
    (fun f x ↦ mapValue_weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b x f.hom) (.of K A) x

private theorem weilRestrictionPointsMulEquiv_mapDomain_weilRestrictionIso_inv :
    weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A (BialgHom.mapDomain
        (twistedCentralizerWeilRestrictionIso hγ hd ψ hσ hφ hσK hφK b).inv.hom y) =
      twistedCentralizerPointsMulEquiv hσK b A y := by
  rw [BialgHom.mapDomain_apply]
  exact apply_comp_twistedCentralizerIsoOfPoints_inv hσK b
    (.of K (Algebra.WeilRestriction K K' (twistedCentralizer hφK
        (evalPoints H (ψ : L →ₐ[K] L') ((mapValue (σ : L →ₐ[K] L)).twistedNorm d b)))))
    (fun A ↦ weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b A)
    (fun f x ↦ mapValue_weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ hφK b x f.hom) (.of K A) y

/-- **The isomorphism `J_b ≅ Res J_c` on points.** Let `x` be a point of `Res J_c` over `A`. The
evaluation in `G₀((K' ⊗[K] A) ⊗[K'] L')` of the corresponding point of `J_b` is the point of `J_c`
over `K' ⊗[K] A` that is given by `x`. -/
theorem evalPoints_mapDomain_twistedCentralizerWeilRestrictionIso_hom :
    evalPoints H (congrInsertBaseChangeLeft K' A ψ :
        A ⊗[K] L →ₐ[K] (K' ⊗[K] A) ⊗[K'] L')
        (twistedCentralizerPointsMulEquiv hσK b A (BialgHom.mapDomain
          (twistedCentralizerWeilRestrictionIso hγ hd ψ hσ hφ hσK hφK b).hom.hom x)) =
      (twistedCentralizerPointsMulEquiv hφK _ (K' ⊗[K] A) (pointsMulEquiv K K' _ A x) :
        WithConv (H →ₐ[K'] (K' ⊗[K] A) ⊗[K'] L')) := by
  rw [← twistedCentralizerBaseChangeEquiv_weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ,
    Algebra.WeilRestriction.coe_twistedCentralizerBaseChangeEquiv_apply,
    twistedCentralizerPointsMulEquiv_mapDomain_weilRestrictionIso_hom]

/-- **The inverse of the isomorphism `J_b ≅ Res J_c` on points.** A point `y` of `J_b` over `A` goes
to the point of `Res J_c` that is given by the evaluation of `y` in
`G₀((K' ⊗[K] A) ⊗[K'] L')`. -/
theorem pointsMulEquiv_mapDomain_twistedCentralizerWeilRestrictionIso_inv :
    (twistedCentralizerPointsMulEquiv hφK _ (K' ⊗[K] A) (pointsMulEquiv K K' _ A
        (BialgHom.mapDomain
          (twistedCentralizerWeilRestrictionIso hγ hd ψ hσ hφ hσK hφK b).inv.hom y)) :
        WithConv (H →ₐ[K'] (K' ⊗[K] A) ⊗[K'] L')) =
      evalPoints H (congrInsertBaseChangeLeft K' A ψ :
        A ⊗[K] L →ₐ[K] (K' ⊗[K] A) ⊗[K'] L') (twistedCentralizerPointsMulEquiv hσK b A y) := by
  rw [← twistedCentralizerBaseChangeEquiv_weilRestrictionPointsMulEquiv hγ hd ψ hσ hφ,
    Algebra.WeilRestriction.coe_twistedCentralizerBaseChangeEquiv_apply,
    weilRestrictionPointsMulEquiv_mapDomain_weilRestrictionIso_inv]

end TauCeti.CommHopfAlgCat
