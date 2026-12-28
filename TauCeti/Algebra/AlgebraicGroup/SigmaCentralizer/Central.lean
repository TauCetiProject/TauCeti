/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
import TauCeti.RingTheory.Flat.Equalizer

/-!
# The `σ`-centralizer of a central point

Let `G = Spec H` be an affine group over a field `K` and let `σ` be an endomorphism of a field
extension `L` of `K` whose fixed field is `K`. If `b ∈ G(L)` is central
(`TauCeti.HopfAlgebra.IsCentralPoint`), then the condition `g b = b σ(g)` on `g ∈ G(A ⊗[K] L)` says
that `g` is fixed by `σ`, and this means that `g` comes from `G(A)`. So the affine group `J_b` is
`G` itself. This applies to `b = 1` and, for commutative `G`, to every `b`.

## Main declarations

* `TauCeti.HopfAlgebra.IsCentralPoint.range_mapValue_includeLeft`: the `σ`-centralizer of a central
  point in `G(A ⊗[K] L)` is the image of `G(A)`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerIsoOfIsCentralPoint`: the isomorphism `J_b ≅ G`. It is
  described on points by `coe_twistedCentralizerPointsMulEquiv_mapDomain_isoOfIsCentralPoint_hom`
  and `mapValue_mapDomain_twistedCentralizerIsoOfIsCentralPoint_inv` in the same namespace.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u

namespace TauCeti

namespace HopfAlgebra.IsCentralPoint

variable {K H L : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L}

/-- **The `σ`-centralizer of a central point.** If the field fixed by `σ` is `K` and `b ∈ G(L)` is
central, then the elements `g` of `G(A ⊗[K] L)` with `g b = b σ(g)` are the images of the elements
of `G(A)`. -/
theorem range_mapValue_includeLeft {b : WithConv (H →ₐ[K] L)}
    (hb : IsCentralPoint b) (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
    (A : Type*) [CommRing A] [Algebra K A] :
    (AlgHom.mapValue (H := H) (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)).range =
      AlgHom.twistedCentralizerBaseChange σ A b := by
  have hfix : {x | σ x = x} = Set.range (Algebra.ofId K L) :=
    Set.ext fun x ↦ ⟨hσ x, by rintro ⟨r, rfl⟩; exact σ.commutes r⟩
  have hfix' : {x : A ⊗[K] L | Algebra.TensorProduct.map (.id K A) σ x = x} =
      Set.range (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L) := by
    have h : (Algebra.TensorProduct.map (.id K A) (Algebra.ofId K L)).comp
        (Algebra.TensorProduct.rid K K A).symm = Algebra.TensorProduct.includeLeft := by
      ext a
      simp
    rw [Algebra.TensorProduct.setOf_map_id_apply_eq_self_eq_range A hfix, ← h, AlgHom.coe_comp]
    exact ((Algebra.TensorProduct.rid K K A).symm.surjective.range_comp _).symm
  ext g
  rw [AlgHom.mem_twistedCentralizerBaseChange_iff, ← hb.commute_mapValue _ g, mul_right_inj,
    eq_comm]
  exact AlgHom.mem_mrange_mapValue_iff_mapValue_eq
    (Algebra.TensorProduct.includeLeft_injective (S := K) (A := A) (algebraMap K L).injective) hfix'

end HopfAlgebra.IsCentralPoint

namespace CommHopfAlgCat

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}
  (hb : HopfAlgebra.IsCentralPoint b)

private noncomputable def pointsMulEquivOfIsCentralPoint (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (H →ₐ[K] A) ≃* AlgHom.twistedCentralizerBaseChange σ A b :=
  (MonoidHom.ofInjective (G := WithConv (H →ₐ[K] A)) (N := WithConv (H →ₐ[K] A ⊗[K] L))
    (f := AlgHom.mapValue (H := H) (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L))
    (AlgHom.mapValue_injective
      (Algebra.TensorProduct.includeLeft_injective (algebraMap K L).injective))).trans
    (MulEquiv.subgroupCongr (hb.range_mapValue_includeLeft hσ A))

private theorem coe_pointsMulEquivOfIsCentralPoint {A : Type u} [CommRing A] [Algebra K A]
    (x : WithConv (H →ₐ[K] A)) :
    (pointsMulEquivOfIsCentralPoint hσ hb A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft x := rfl

private theorem mapValue_pointsMulEquivOfIsCentralPoint {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (x : WithConv (H →ₐ[K] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
        (pointsMulEquivOfIsCentralPoint hσ hb A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      pointsMulEquivOfIsCentralPoint hσ hb B (AlgHom.mapValue φ x) := by
  rw [coe_pointsMulEquivOfIsCentralPoint, coe_pointsMulEquivOfIsCentralPoint,
    AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, Algebra.TensorProduct.map_comp_includeLeft]

/-- **The `σ`-centralizer of a central point is the whole group.** If the field fixed by `σ` is `K`
and `b ∈ G(L)` is central, then the affine group `J_b` over `K` is isomorphic to `G`. -/
noncomputable def twistedCentralizerIsoOfIsCentralPoint :
    twistedCentralizer hσ b ≅ _root_.CommHopfAlgCat.of K H :=
  twistedCentralizerIsoOfPoints hσ b (.of K H) (fun A ↦ pointsMulEquivOfIsCentralPoint hσ hb A)
    fun φ ↦ mapValue_pointsMulEquivOfIsCentralPoint hσ hb φ.hom

/-- On points, `twistedCentralizerIsoOfIsCentralPoint` identifies `x ∈ G(A)` with its image in
`G(A ⊗[K] L)`. -/
theorem coe_twistedCentralizerPointsMulEquiv_mapDomain_isoOfIsCentralPoint_hom {A : Type u}
    [CommRing A] [Algebra K A] (x : WithConv (H →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerIsoOfIsCentralPoint hσ hb).hom.hom x) : WithConv (H →ₐ[K] A ⊗[K] L)) =
        AlgHom.mapValue Algebra.TensorProduct.includeLeft x := by
  rw [BialgHom.mapDomain_apply, ← coe_pointsMulEquivOfIsCentralPoint hσ hb x]
  exact congrArg Subtype.val
    (twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom hσ b (.of K H)
      (fun A ↦ pointsMulEquivOfIsCentralPoint hσ hb A)
      (fun φ ↦ mapValue_pointsMulEquivOfIsCentralPoint hσ hb φ.hom) (.of K A) x)

/-- The inverse of `twistedCentralizerIsoOfIsCentralPoint` sends a point of `J_b` to the point of
`G(A)` that has the same image in `G(A ⊗[K] L)`. -/
theorem mapValue_mapDomain_twistedCentralizerIsoOfIsCentralPoint_inv {A : Type u}
    [CommRing A] [Algebra K A] (y : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    AlgHom.mapValue Algebra.TensorProduct.includeLeft (BialgHom.mapDomain
      (twistedCentralizerIsoOfIsCentralPoint hσ hb).inv.hom y) =
        (twistedCentralizerPointsMulEquiv hσ b A y : WithConv (H →ₐ[K] A ⊗[K] L)) := by
  rw [BialgHom.mapDomain_apply, ← coe_pointsMulEquivOfIsCentralPoint hσ hb]
  exact congrArg Subtype.val (apply_comp_twistedCentralizerIsoOfPoints_inv
    hσ b (.of K H) (fun A ↦ pointsMulEquivOfIsCentralPoint hσ hb A)
    (fun φ ↦ mapValue_pointsMulEquivOfIsCentralPoint hσ hb φ.hom) (.of K A) y)

end CommHopfAlgCat

end TauCeti
